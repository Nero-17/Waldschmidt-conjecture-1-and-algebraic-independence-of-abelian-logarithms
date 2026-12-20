import Q484.Crystal.TraceFree

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
variable {L U : Type*} [Field L] [Infinite L] [Field U] [Algebra L U]
private theorem velu_local_order (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)
    (u : U) (n : ℕ) (hn : 0 < n) (hu : u ∈ R) (ho : (f u).order = -(n : ℤ)) :
    u ∈ traceFiltration R (localCoeff f) n ∧ localCoeff f (-(n : ℤ)) u ≠ 0 := by
  refine ⟨⟨hu,fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩,?_⟩
  change (f u).coeff (-(n : ℤ)) ≠ 0
  rw [← ho]
  apply HahnSeries.coeff_order_eq_zero.not.mpr
  intro h
  rw [h,HahnSeries.order_zero] at ho
  omega

theorem deuring72_velu_compare {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)

    (regular : ∀ z ∈ R, (∀ a : H, a • z = z) →
      (∀ i : ℤ, i < 0 → (f z).coeff i = 0) → ∃ b : L, z = algebraMap L U b)
    (V : WeierstrassCurve L) (x y u v : U)
    (hx : x ∈ invariantPart H R.toSubmodule) (hy : y ∈ invariantPart H R.toSubmodule)
    (hu : ∀ a : H, a • u ∈ R) (hv : ∀ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (reg : ∀ a : H, a ≠ 1 → 0 ≤ (f (a • u)).order ∧ 0 ≤ (f (a • v)).order) :
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      (∑ i : H, i • u) = algebraMap L U a * x + algebraMap L U b ∧
      (∑ i : H, i • v) = algebraMap L U c * y + algebraMap L U d * x + algebraMap L U e := by
  let S := R ⊓ (FixedPoints.intermediateField (F := L) (E := U) H).toSubalgebra
  have hs : ∀ z ∈ S, (∀ i : ℤ, i < 0 → (f z).coeff i = 0) →
      ∃ b : L, z = algebraMap L U b := fun z hz => regular z hz.1 hz.2
  have hn := trace_no_simple W f S hs x y hx hy ox oy h
  obtain ⟨oX,cX,_⟩ := trace_orbit_expansion (⊤ : Subfield L) H f u 2 (by decide) ou
    (fun a ha => (reg a ha).1) (fun _ _ => trivial)
  obtain ⟨oY,cY,_⟩ := trace_orbit_expansion (⊤ : Subfield L) H f v 3 (by decide) ov
    (fun a ha => (reg a ha).2) (fun _ _ => trivial)
  obtain ⟨hx',nx⟩ := velu_local_order f S.toSubmodule x 2 (by decide) hx ox
  obtain ⟨hy',ny⟩ := velu_local_order f S.toSubmodule y 3 (by decide) hy oy
  obtain ⟨hX',nX⟩ := velu_local_order f S.toSubmodule _ 2 (by decide)
    (trace_mem_invariantPart H R.toSubmodule u hu) oX
  obtain ⟨hY',nY⟩ := velu_local_order f S.toSubmodule _ 3 (by decide)
    (trace_mem_invariantPart H R.toSubmodule v hv) oY
  refine trace_compare (traceFiltration S.toSubmodule (localCoeff f)) (localCoeff f (-2))
    (localCoeff f (-3)) hn (trace_drop _ _ 1) (trace_drop _ _ 2) x y _ _
    hx' hy' hX' hY' nx ny nX nY (leading_map f W x y ox oy h) ?_
  change (f (∑ a : H, a • v)).coeff (-3) ^ 2 = (f (∑ a : H, a • u)).coeff (-2) ^ 3
  change (f (∑ a : H, a • v)).coeff (-3) = (f v).coeff (-3) at cY
  change (f (∑ a : H, a • u)).coeff (-2) = (f u).coeff (-2) at cX
  rw [cY,cX]
  exact leading_map f V u v ou ov src

#print axioms deuring72_velu_compare
end Q484.CrystalFull
