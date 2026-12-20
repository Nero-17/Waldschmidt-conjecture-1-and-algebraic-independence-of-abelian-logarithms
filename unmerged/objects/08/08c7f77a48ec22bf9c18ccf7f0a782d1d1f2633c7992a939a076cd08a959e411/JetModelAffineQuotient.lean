import Q484.CrystalFull.JetModelEtaleTorsion
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {A : Type} [CommRing A]

theorem jetModelAffineQuotient (W : WeierstrassCurve A) (N : ℕ)
    (I : Ideal (MvPolynomial Bool A))
    [Module.Finite A (MvPolynomial Bool A ⧸ I)] [Algebra.Etale A (MvPolynomial Bool A ⧸ I)]
    (rank : Module.finrank A (MvPolynomial Bool A ⧸ I) + 1 = N^2)
    (zeros : ∀ (F : Type) [Field F] [DecidableEq F] [Algebra A F], ∀ v : Bool → F,
      (∀ p ∈ I, aeval v p = 0) ↔
        ∃ h : (W.map (algebraMap A F)).toAffine.Nonsingular (v false) (v true),
          N • (Point.some _ _ h : (W.map (algebraMap A F)).toAffine.Point) = 0) :
    JetModelEtaleTorsion W N := by
  let q := Ideal.Quotient.mkₐ A I
  refine ⟨MvPolynomial Bool A ⧸ I,inferInstance,inferInstance,inferInstance,inferInstance,rank,
    q (X false),q (X true),?_⟩
  intro F _ _ _
  let E := (W.map (algebraMap A F)).toAffine
  let v := fun f : (MvPolynomial Bool A ⧸ I) →ₐ[A] F => fun i => f (q (X i))
  have eq (f : (MvPolynomial Bool A ⧸ I) →ₐ[A] F) : aeval (v f) = f.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have valid (f : (MvPolynomial Bool A ⧸ I) →ₐ[A] F) := (zeros F (v f)).mp (by
    intro p hp
    rw [eq,AlgHom.comp_apply,show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero])
  let b : ((MvPolynomial Bool A ⧸ I) →ₐ[A] F) → {P : E.Point // N • P = 0 ∧ P ≠ 0} :=
    fun f => ⟨Point.some _ _ (valid f).choose,(valid f).choose_spec,by intro h; cases h⟩
  have inj : Function.Injective b := by
    intro f g h
    have t := congrArg Subtype.val h
    change Point.some _ _ (valid f).choose = Point.some _ _ (valid g).choose at t
    rw [Point.some.injEq] at t
    have e : v f = v g := by funext i; cases i; exact t.1; exact t.2
    exact Ideal.Quotient.algHom_ext A (show f.comp q = g.comp q by rw [← eq,← eq,e])
  have surj : Function.Surjective b := by
    rintro ⟨P,hp,nt⟩
    cases P with
    | zero => exact (nt rfl).elim
    | some x y h =>
      let w := fun i : Bool => if i then y else x
      have hz := (zeros F w).mpr ⟨h,hp⟩
      let f := Ideal.Quotient.liftₐ I (aeval w) hz
      have ew : v f = w := by
        funext i
        change (f.comp q) (X i) = _
        rw [show f.comp q = aeval w from Ideal.Quotient.liftₐ_comp I _ hz,aeval_X]
      refine ⟨f,Subtype.ext ?_⟩
      change Point.some _ _ (valid f).choose = Point.some x y h
      rw [Point.some.injEq]
      exact ⟨congrFun ew false,congrFun ew true⟩
  exact ⟨Equiv.ofBijective b ⟨inj,surj⟩,fun _ => ⟨rfl,rfl⟩⟩
end
end Q484.CrystalFull
