"""Construct exact blockwise integer Gram decompositions for replica certificates."""

from math import lcm
from fractions import Fraction

def qutrit_blocks(A):
    """Find components of a four-qutrit matrix and order by color symmetry."""
    unseen=set(range(len(A)))
    groups=[]
    while unseen:
        todo=[min(unseen)]; component=set()
        while todo:
            i=todo.pop()
            if i not in unseen: continue
            unseen.remove(i);component.add(i)
            todo.extend(j for j in unseen if A[i][j])
        # Sort equal blocks using a canonical relabeling of the three colors.
        def relabel(i,perm):
            return sum(perm[(i//(3**k))%3]*(3**k) for k in range(4))
        from itertools import permutations
        _,order=min((tuple(sorted(relabel(i,p) for i in component)),
                     sorted(component,key=lambda i:relabel(i,p))) for p in permutations(range(3)))
        groups.append(order)
    return groups


def make_ldl(A, groups=None):
    """Use a supplied block partition, or recover the four-qutrit partition."""
    n=len(A)
    assert all(A[i][j]==A[j][i] for i in range(n) for j in range(i))
    if groups is None:
        groups = qutrit_blocks(A)
    assert sorted(i for block in groups for i in block) == list(range(n))
    weights=[]; vectors=[None]*n; keys=[None]*n
    for idx,block in enumerate(groups):
        a=[[Fraction(A[i][j]) for j in block] for i in block]
        L=[];D=[]
        for k in range(len(block)):
            pivot=a[k][k]
            assert pivot>=0, (block,k,pivot)
            if not pivot:
                assert not any(a[k])
                continue
            q=[a[i][k]/pivot for i in range(len(block))]
            den=lcm(*(v.denominator for v in q))
            L.append([int(v*den) for v in q])
            D.append(pivot/(den*den))
            a=[[t-pivot*r*s for t,s in zip(row,q)] for row,r in zip(a,q)]
        weights.append(D)
        for row,i in enumerate(block):
            keys[i]=idx
            vectors[i]=[v[row] for v in L]
            while vectors[i] and not vectors[i][-1]:vectors[i].pop()
    d=[lcm(*(w.denominator for w in D)) for D in weights]
    W=[[int(z*w) for w in D] for D,z in zip(weights,d)]
    for i in range(n):
        for j in range(n):
            rhs=sum(w*x*y for w,x,y in zip(W[keys[i]],vectors[i],vectors[j])) if keys[i]==keys[j] else 0
            assert rhs==d[keys[i]]*A[i][j]
    return d,keys,W,vectors

def table(fun,kind,domain,vals):
    prefix=f'private def {fun} ({domain}) : {kind} :=\n  '
    def branch(ids,height):
        l0,l1=ids[0],ids[-1]
        if l0==l1:return vals[l0]
        if all(vals[i]==vals[l0] for i in ids):return vals[l0]
        if domain=='i : Four Qut':
            coord=['i.1.val','i.2.1.val','i.2.2.1.val','i.2.2.2.val'][height]
            n=len(ids)//3
            a,b,c=[branch(ids[j*n:(j+1)*n],height+1) for j in range(3)]
            return f'(if {coord} == 0 then {a} else if {coord} == 1 then {b} else {c})'
        else:
            n=len(ids)//2
            a,b=branch(ids[:n],height+1),branch(ids[n:],height+1)
            return f'(if b < {ids[n]} then {a} else {b})'
    return prefix+branch(list(range(len(vals))),0)+'\n'

def certificate(matrix,name,expr):
    d,k,W,V=make_ldl(matrix)
    vectors=list(dict.fromkeys(tuple(q) for q in V))
    denoms=list(dict.fromkeys(d))
    weights=list(dict.fromkeys(tuple(q) for q in W))
    lines=[]
    for i,z in enumerate(vectors):
        lines.append(f'private def {name}V{i} : List ℤ := {list(z)}')
    for i,z in enumerate(denoms):
        lines.append(f'private def {name}D{i} : ℕ := {z}')
    for i,z in enumerate(weights):
        lines.append(f'private def {name}W{i} : List ℕ := {list(z)}')
    lines.append(table(name+'Row','List ℤ','i : Four Qut',[name+'V'+str(vectors.index(tuple(q))) for q in V]))
    lines.append(table(name+'Key','ℕ','i : Four Qut',list(map(str,k))))
    lines.append(table(name+'Scale','ℕ','b : ℕ',[name+'D'+str(denoms.index(z)) for z in d]))
    lines.append(table(name+'Weights','List ℕ','b : ℕ',[name+'W'+str(weights.index(tuple(q))) for q in W]))
    lines.append(f'''set_option maxHeartbeats 5000000 in
theorem {name} : (castQ ({expr})).PosSemidef := by
  apply GramCheck.psd _ {name}Scale {name}Key {name}Weights {name}Row
  · decide +kernel
  · decide +kernel
''')
    return '\n'.join(lines)
