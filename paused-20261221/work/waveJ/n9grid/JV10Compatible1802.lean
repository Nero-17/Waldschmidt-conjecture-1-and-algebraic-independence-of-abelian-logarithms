import JV10Period1720
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Division Q484.Readout Q484.Geometry Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem compatiblePeriodLabels1802 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} (E : VectorExtension A) {N n : ℕ} [NeZero N]
    (Q₀ : fieldRows E.total Ω)
    {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T]
    (k : fieldRows E.total Ω →+ T) (kinj : Function.Injective k)
    (alg : ∀ t : T, N • t = 0 → ∃ y, k y = t)
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (periodExp : V →+ T)
    (onto : Function.Surjective periodExp)
    (ker : ∀ z : Fin n → ℂ, periodExp (basis z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ label : (Fin n → ZMod N) →+ fieldRows E.total (levelField N Q₀),
      Function.Injective label ∧ (∀ y, N • y = 0 → ∃ x, label x = y) ∧
      (∀ x, k (towerPoints K (levelField N Q₀) Ω E.total (label x)) =
        periodValue (periodExp.comp basis.toLinearMap.toAddMonoidHom) N x) ∧
      ∀ (ℓ : ℕ) [NeZero ℓ], ℓ ∣ N →
      ∃ small : (Fin n → ZMod ℓ) →+ fieldRows E.total (levelField N Q₀),
        Function.Injective small ∧
        (∀ x : Fin n → ℕ, (N / ℓ) • label (fun i => (x i : ZMod N)) =
          small (fun i => (x i : ZMod ℓ))) ∧
        ∀ {L : Type} [Field L] [Algebra K L] (σ : (levelField N Q₀) →ₐ[K] L)
          (x : Fin n → ℕ), (N / ℓ) • receivingPoints E σ (label (fun i => (x i : ZMod N))) =
            receivingPoints E σ (small (fun i => (x i : ZMod ℓ))) := by
  obtain ⟨large,hperiod,honto,hinj,compat⟩ := periodLabels_uniform N
    (AddMonoidHom.id (fieldRows E.total Ω)) (fun _ _ h => h) (fun y _ => ⟨y,rfl⟩)
    k kinj alg basis periodExp onto ker
  obtain ⟨label,hext,hi,ho⟩ := descendLabels1720 E Q₀ large hinj honto
  refine ⟨label,hi,ho,?_,?_⟩
  · intro x
    rw [hext]
    exact hperiod x
  intro ℓ inst hd
  obtain ⟨smallΩ,hinjΩ,hscale⟩ := compat ℓ hd
  have ht (v : Fin n → ZMod ℓ) : N • smallΩ v = 0 := by
    have hv : ℓ • smallΩ v = 0 := by
      rw [← map_nsmul, show ℓ • v = 0 by
        funext i
        simp [Pi.smul_apply,nsmul_eq_mul],map_zero]
    obtain ⟨c,hc⟩ := hd
    rw [hc,Nat.mul_comm, mul_smul,hv,smul_zero]
  choose g hg using fun x => torsion_descends_to_level N Q₀ (smallΩ x) (ht x)
  have inj := towerPoints_injective K (levelField N Q₀) Ω E.total
  let small : (Fin n → ZMod ℓ) →+ fieldRows E.total (levelField N Q₀) :=
    { toFun := g
      map_zero' := inj (by rw [hg,map_zero,map_zero])
      map_add' := fun x y => inj (by rw [hg,map_add,map_add,hg,hg]) }
  have he (x : Fin n → ℕ) : (N / ℓ) • label (fun i => (x i : ZMod N)) =
      small (fun i => (x i : ZMod ℓ)) := by
    apply inj
    rw [map_nsmul,hext]
    exact (hscale x).trans (hg _).symm
  refine ⟨small,?_,he,?_⟩
  · intro x y h
    apply hinjΩ
    rw [← hg x,← hg y]
    exact congrArg (towerPoints K (levelField N Q₀) Ω E.total) h
  · intro L field algL σ x
    rw [← map_nsmul,he]
end Q484.ReceivingFull
