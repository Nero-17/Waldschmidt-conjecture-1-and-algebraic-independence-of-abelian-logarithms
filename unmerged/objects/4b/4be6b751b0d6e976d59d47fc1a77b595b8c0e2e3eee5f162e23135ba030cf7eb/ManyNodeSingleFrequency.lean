import Q484.JointCrystal.ManyNodeFixedPerm
import Q484.JointCrystal.ManyNodeAllFrequency
namespace Q484.JointCrystal
open Q484.Height Q484.Upper Q484.Crystal Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J) (i : I)

def manyNodeSingleMode (j : Option (Fin 2)) (t : Fin 2) (z : ℤ)
    (k : Option (Fin 2)) (a : Fin 2) : ℤ :=
  if k = j then if a = t then z else 0 else 0

theorem manyNodeScalarFrequency (z : ℤ) :
    manyNodeFrequency h i z 0 = Pi.single (h.symm .scalar) z := by
  simp [manyNodeFrequency]

theorem manyNodeLogFrequency (t : Fin 2) (z : ℤ) :
    manyNodeFrequency h i 0 (manyNodeSingleMode none t (-z)) =
      Pi.single (h.symm (.log i t)) z := by
  simp [manyNodeFrequency,manyNodeSingleMode,apply_ite (Pi.single _),← Pi.single_neg]

theorem manyNodeMovingFrequency (t j : Fin 2) (z : ℤ) :
    manyNodeFrequency h i 0 (manyNodeSingleMode (some j) t z) =
      Pi.single (h.symm (.moving t j)) z := by
  simp [manyNodeFrequency,manyNodeSingleMode,apply_ite (Pi.single _)]

theorem manyNodeFixedFrequency [LinearOrder I] (e : Fin d ≃ Col I (PairIndex I))
    (t j : Fin 2) (z : ℤ) :
    manyNodeFrequency (e.trans manyNodeSwap) i 0 (manyNodeSingleMode (some j) t z) =
      Pi.single (e.symm (.fixed t j)) z :=
  manyNodeMovingFrequency (e.trans manyNodeSwap) i t j z

local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeAxisChar {K : Type} [Field K]
    (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (u : Fin d → ℤ) (l : Fin d) :
    (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ)
      (curveBoxDual_bijective M hM κ) (fun j => ((Pi.single l (u l) : Fin d → ℤ) j : ZMod N)) y : K)) =
    manyNodeAxisPhase M hM u l := by
  funext y
  rw [curveBoxPhase M hM κ τ ζ hζ χ hχ,curvePhaseGrid]
  simp [manyNodeAxisPhase,Pi.single_apply,ite_mul]

#print axioms manyNodeAxisChar
end
end Q484.JointCrystal

