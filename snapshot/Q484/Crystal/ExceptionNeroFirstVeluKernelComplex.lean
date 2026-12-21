import Q484.Crystal.ExceptionNeroFirstPeriodQuotientKernel
import Q484.Crystal.ExceptionNeroFirstVeluKerFiniteAt

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

private theorem veluKernelRelabel {A B C D U Z : Type} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup U]
    (q : A →+ B) (vc : C →+ U) (ι : A →+ C) (inj : Function.Injective ι)
    (a : A ≃+ D) (φ : D →+ Z) (eq : ∀ x, φ (a x) = 0 ↔ q x = 0)
    (map : q.ker.map ι = vc.ker) [Finite φ.ker] :
    Finite vc.ker ∧ Nat.card vc.ker = Nat.card φ.ker ∧
      ∃ e : φ.ker ≃+ vc.ker, ∀ x, (e x).val = ι (a.symm x.val) := by
  let f : φ.ker →+ vc.ker := {
    toFun := fun x => ⟨ι (a.symm x.val), by
      rw [← map]
      exact ⟨a.symm x.val,(eq _).mp (by rw [a.apply_symm_apply]; exact x.property),rfl⟩⟩
    map_zero' := by
      apply Subtype.ext
      change ι (a.symm 0) = 0
      rw [map_zero,map_zero]
    map_add' := by
      intro x y
      apply Subtype.ext
      change ι (a.symm (x.val+y.val)) = ι (a.symm x.val) + ι (a.symm y.val)
      rw [map_add,map_add] }
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (a.symm.injective (inj (congrArg (fun z : vc.ker => z.val) h)))
    · intro y
      have hy : y.val ∈ q.ker.map ι :=
        (congrArg (fun H : AddSubgroup C => y.val ∈ H) map).mpr y.property
      obtain ⟨x,hx,hxy⟩ := hy
      refine ⟨⟨a x,(eq x).mpr hx⟩,Subtype.ext ?_⟩
      change ι (a.symm (a x)) = y.val
      rw [a.symm_apply_apply,hxy]
  let e := AddEquiv.ofBijective f bij
  exact ⟨Finite.of_injective e.symm e.symm.injective,
    (Nat.card_congr e.toEquiv).symm,e,fun _ => rfl⟩

theorem firstVeluKernelComplex {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
    {E F : WeierstrassCurve.Affine K} (d : CurveBetti E L)
    (u : Point (E.baseChange L) →+ Point (F.baseChange L))
    (vc : Point ((E.baseChange L).baseChange ℂ) →+ Point ((F.baseChange L).baseChange ℂ))
    (compat : ∀ x, complexPointEmbedding F L (u x) = vc (complexPointEmbedding E L x))
    (j : Fin 4)
    (dual : Point ((F.baseChange L).baseChange ℂ) →+ Point ((E.baseChange L).baseChange ℂ))
    (degree : ∀ x, dual (vc x) = firstDenominator j ^ 2 • x)
    (count : TraceTorsionCount.{0} (ringChar L))
    (S : WeierstrassCurve L) [S.IsElliptic] {Z : Type} [AddCommGroup Z]
    (a : Point (E.baseChange L) ≃+ S.toAffine.Point) (b : Point (F.baseChange L) ≃+ Z)
    (kill : ∀ x, x ∈ (b.toAddMonoidHom.comp (u.comp a.symm.toAddMonoidHom)).ker →
      (4900 : ℕ) • x = 0) :
    let φ := b.toAddMonoidHom.comp (u.comp a.symm.toAddMonoidHom)
    Finite vc.ker ∧ Nat.card vc.ker = Nat.card φ.ker ∧
      ∃ e : φ.ker ≃+ vc.ker, ∀ x, (e x).val = complexPointEmbedding E L (a.symm x.val) := by
  intro φ
  letI : Finite φ.ker := firstVeluKerFiniteAt count S φ kill
  have mapped := firstPeriodQuotientKernel d u vc compat j (by
    intro y hy
    rw [← degree,hy,map_zero])
  refine veluKernelRelabel u vc _ (complexPointEmbedding_injective E L) a φ ?_ mapped
  intro x
  change b (u (a.symm (a x))) = 0 ↔ u x = 0
  rw [a.symm_apply_apply,← b.map_zero,b.injective.eq_iff]

#print axioms firstVeluKernelComplex
end Q484.Crystal.NeroFirstCopy
