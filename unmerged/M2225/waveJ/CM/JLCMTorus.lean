import Mathlib.RingTheory.RootsOfUnity.Basic

namespace Q484.JointCrystal

def cm_torus_torsion_labels (I K : Type*) [Field K] (n : ℕ) :
    {x : I → Additive Kˣ // n • x = 0} ≃ (I → rootsOfUnity n K) where
  toFun x i := ⟨(x.val i).toMul, by
    have hi := congrFun x.property i
    change n • x.val i = (0 : Additive Kˣ) at hi
    change (x.val i).toMul ^ n = 1
    exact congrArg Additive.toMul hi⟩
  invFun y := ⟨fun i => Additive.ofMul (y i).val, by
    funext i
    change n • Additive.ofMul (y i).val = (0 : Additive Kˣ)
    have hi : (y i).val ^ n = 1 := (y i).property
    exact congrArg Additive.ofMul hi⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rfl
  right_inv y := by
    funext i
    apply Subtype.ext
    rfl

end Q484.JointCrystal
