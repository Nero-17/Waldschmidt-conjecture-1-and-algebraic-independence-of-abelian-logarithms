import Q484.Crystal.ExceptionDeuringDenReadN7
import Q484.Crystal.ExceptionDeuringJointSpecialN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 2000000
theorem firstDeuringDenUniqueN7 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (W : WeierstrassCurve.Affine R)
    {i i' : W.CoordinateRing →ₐ[R] A} {g g' : pdInfinityRing W →ₐ[R] A}
    {B B' : pdInfinityRing W} {E D E' D' : W.CoordinateRing}
    (hi : Function.Injective i') (hg : Function.Injective g')
    (hx : i (traceFrobX W) = i' (traceFrobX W)) (hy : i (traceFrobY W) = i' (traceFrobY W))
    (ht : g (traceFrobT W) = g' (traceFrobT W)) (hz : g (traceFrobZ W) = g' (traceFrobZ W))
    (hb : g B = g' B') (he : i E = i' E') (hd : i D = i' D') :
    B = B' ∧ E = E' ∧ D = D' := by
  have ei : i = i' := trace_transport_u_ext W _ _ hx hy
  have eg : g = g' := trace_infinity_ext W _ _ ht hz
  subst i
  subst g
  exact ⟨hg hb, hi he, hi hd⟩
theorem firstDeuringInfinityGeneratorsN7 {O M K : Type*}
    [CommRing O] [Field M] [Field K] [Algebra O M] [Algebra O K]
    (W : WeierstrassCurve.Affine O)
    (i : pdInfinityRing W →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (r : pdInfinityRing W →ₐ[O] K)
    (ht : ∀ b : R, i (traceFrobT W) = b.val → r (traceFrobT W) = v b)
    (hz : ∀ b : R, i (traceFrobZ W) = b.val → r (traceFrobZ W) = v b) :
    ∀ a (b : R), i a = b.val → r a = v b := by
  subst R
  have eq : r = v.comp i.rangeRestrict :=
    trace_infinity_ext W _ _ (ht _ rfl) (hz _ rfl)
  intro a b h
  have e : i.rangeRestrict a = b := Subtype.ext h
  rw [eq, AlgHom.comp_apply, e]
theorem firstDeuringAtlasImageYN7 {F : Type} [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve F) [D.IsElliptic] [DecidableEq D.toAffine.FunctionField]
    (atlas : TraceAtlas D.toAffine) {L : Type} [Field L] [Algebra F L]
    (m : D.toAffine.FunctionField →ₐ[F] L) :
    traceGenericY D.toAffine ≠ 0 ∧ m (traceGenericY D.toAffine) ≠ 0 := by
  have hy : traceGenericY D.toAffine ≠ 0 := by
    intro h
    have oy := atlas.oy
    rw [h, map_zero, HahnSeries.order_zero] at oy
    norm_num at oy
  exact ⟨hy, fun h => hy (m.injective (h.trans (map_zero m).symm))⟩
theorem firstDeuringFractionCrossN7 {R R₂ k K : Type*} [CommRing R] [CommRing R₂]
    [Field k] [Field K] [Algebra k K] {X' Y' : K}
    (f : R →+* Algebra.adjoin k ({X',Y'} : Set K))
    (f₂ : R₂ →+* Algebra.adjoin k ({X',Y'} : Set K)) (a b : R) (a₂ b₂ : R₂) :
    let j := (Algebra.adjoin k ({X',Y'} : Set K)).val.toRingHom
    j (f b) ≠ 0 → j (f₂ b₂) ≠ 0 →
    j (f a) / j (f b) = j (f₂ a₂) / j (f₂ b₂) →
    f a * f₂ b₂ = f₂ a₂ * f b := by
  intro j nz nz₂ same
  have hj : Function.Injective j := Subtype.val_injective
  apply hj
  rw [map_mul, map_mul]
  exact (div_eq_div_iff nz nz₂).mp same
open MvPolynomial in
theorem firstDeuringPairEvalN7 {O M k K : Type*} [CommRing O] [Field M] [Algebra O M]
    [Field k] [Field K] [Algebra k K] (x y : M) (X Y : K) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let A := Algebra.adjoin k ({X,Y} : Set K)
    let x' : R := ⟨x,Algebra.subset_adjoin (by simp)⟩
    let y' : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
    ∀ (f : R →+* A) (ρ : O →+* k),
    (∀ c, (f (algebraMap O R c) : K) = algebraMap k K (ρ c)) →
    (f x' : K) = X → (f y' : K) = Y →
    ∀ P : MvPolynomial (Fin 2) O,
      (f (eval₂Hom (algebraMap O R) ![x',y'] P) : K) =
      eval₂Hom (algebraMap k K) ![X,Y] (MvPolynomial.map ρ P) := by
  intro R A x' y' f ρ hc hx hy P
  let F := A.val.toRingHom.comp f
  change F (eval₂Hom (algebraMap O R) ![x',y'] P) = _
  have h (i : Fin 2) : F (![x',y'] i) = ![X,Y] i := by
    fin_cases i
    · exact hx
    · exact hy
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
    exact hc c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', hp, h]
#print axioms firstDeuringPairEvalN7
#print axioms firstDeuringFractionCrossN7
#print axioms firstDeuringDenUniqueN7
#print axioms firstDeuringAtlasImageYN7
#print axioms firstDeuringInfinityGeneratorsN7
end Q484.Crystal.NeroFirstCopy
