module

public import LeanPlayground.E17.DimFourKernel
public import LeanPlayground.E17.DimFourMiddle

/-! The initial third-moment operator on the same scale as the integer witnesses. -/
@[expose] public noncomputable section
namespace E17.DimFour

def g0 : IntOp := iScale scale (guard iKernel)

end E17.DimFour
