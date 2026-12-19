import Q484.CrystalFull.JointEvalBridge31

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstJointEvalCancel33 {κ : Type*} [Field κ]
    (Y Z C : WeierstrassCurve.Affine κ) (hy : Y = C) (hz : Z = C)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) κ)
    (h : firstFourEval25 Y b e d v) (h' : firstFourEval25 Z b' e' d' v) :
    (hy ▸ b : pdInfinityRing C) = (hz ▸ b' : pdInfinityRing C) ∧
    (hy ▸ e : C.CoordinateRing) = (hz ▸ e' : C.CoordinateRing) ∧
    (hy ▸ d : C.CoordinateRing) = (hz ▸ d' : C.CoordinateRing) := by
  subst Y
  subst Z
  have ne : traceFrobY C ≠ 0 := by
    rw [← show CoordinateRing.basis C 1 = traceFrobY C from CoordinateRing.basis_one]
    exact (CoordinateRing.basis C).ne_zero 1
  exact ⟨h.2.1.symm.trans h'.2.1,
    mul_left_cancel₀ ne (h.2.2.1.symm.trans h'.2.2.1),
    h.2.2.2.symm.trans h'.2.2.2⟩

theorem firstJointEvalRead33 {κ A : Type*} [Field κ] [CommRing A]
    (Y Z C : WeierstrassCurve.Affine κ) (hy : Y = C) (hz : Z = C)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) κ)
    (h : firstFourEval25 Y b e d v) (h' : firstFourEval25 Z b' e' d' v)
    (f : C.CoordinateRing →+* A) (s : pdInfinityRing C →+* A) :
    s (hy ▸ b : pdInfinityRing C) = s (hz ▸ b' : pdInfinityRing C) ∧
    f (hy ▸ e : C.CoordinateRing) = f (hz ▸ e' : C.CoordinateRing) ∧
    f (hy ▸ d : C.CoordinateRing) = f (hz ▸ d' : C.CoordinateRing) := by
  obtain ⟨hb,he,hd⟩ := firstJointEvalCancel33 Y Z C hy hz b e d b' e' d' v h h'
  exact ⟨congrArg s hb, congrArg f he, congrArg f hd⟩

#print axioms firstJointEvalCancel33
#print axioms firstJointEvalRead33
end Q484.Crystal.NeroFirstCopy
