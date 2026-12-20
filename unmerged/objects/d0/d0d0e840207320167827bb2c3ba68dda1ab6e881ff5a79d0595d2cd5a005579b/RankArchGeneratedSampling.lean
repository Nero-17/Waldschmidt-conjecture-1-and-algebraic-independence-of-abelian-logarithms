import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightFull.RankArchGeneratedFamily
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e₀ : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e₀]
    (s : ∀ i, standardObject A e₀ i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e₀ s c g₂)

variable (k : Fin E.degree) (τ : F →ₐ[L] ℂ)

open Q484.Upper Q484.Crystal Q484.FourierCut
variable {I G : Type} [LinearOrder I] [AddCommGroup G] [CharZero F] {d N : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)
local notation "B₀" => (A.pointsOver F)

include data τ in
theorem rankArchGeneratedSampling (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e₀ i)
    (π : I → G →+ B₀) (R Q : G) (hQ : N • Q = R) (b : I → F)
    (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ (h : I → U →+ E.ambientPoints F) (r₀ : U), r₀.val = R ∧
      (∀ i x, E.project _ (h i x) = π i x.val) ∧
      (∀ i, rankArchTorusSectionBeta E e₀ s c k (h i r₀) = b i) ∧
      (∀ i (x : U), ∃ m : ℤ, N • h i x = m • h i r₀ ∧ N • x.val = m • R) ∧
      (∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0) ∧
      ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (e : Fin d ≃ Col I J)
    (β : killedBy N B₀ ≃+ ZMod N × ZMod N) (coord : B₀ → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {C : Type} [AddCommGroup C] (P : B₀ →+ C) (inj : Function.Injective P)
    (D : AddSubgroup C) (param : Q484.HeightDisk.parameterDisk p K ≃+ D)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (ht : ∀ (a : Row × Cent) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N) (small : ∀ i, π i R ∈ D.comap P)
    (ρ : J → G → F)
    (W : J → E.ambientPoints F → K),
      let H := D.comap P
      let V := fun j : J => fun x : U => W j (h j.val.1 x)
      ∀ (laws : ∀ (a : U), N • a = 0 →
        (∀ i, rankArchTorusRow (π i) H a.val ≠ 0 ∧ rankArchTorusRow (π i) H (R + a.val) ≠ 0) →
        ∀ j,
        let good := fun g : U => rankArchTorusRow (π j.val.1) H g.val ≠ 0
        (∀ u : U, good u → σ (ρ j u.val) / V j u ≠ 0) ∧
        (∀ u t : U, good u → good t → good (u+t) →
          σ (ρ j (u+t).val) / V j (u+t) = σ (ρ j u.val) / V j u * (σ (ρ j t.val) / V j t)) ∧
        ∃ u : U, good u ∧ σ (ρ j (R+u.val)) / V j (r₀+u) =
          NormedSpace.exp (gamma j) * (σ (ρ j u.val) / V j u))
    (axis : ∀ b j a, a ∈ U → ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F)),
    ∃ (r : Row) (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), rankArchTorusRow (π i) H (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) =
      QuotientAddGroup.mk' H (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : Y) (j : J),
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)
    rankArchTorusRow (π j.val.1) H g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j ⟨g,rankArchOrbitMem n Q basis _⟩ = σ (ρ j g) := by
  intro U
  obtain ⟨h,proj,base,div,zero⟩ := rankArchGeneratedFamily E e₀ s c g₂ data k τ hc hs
    N (NeZero.pos N) π Q R hQ b free
  have hr : R ∈ U := by
    rw [← hQ]
    exact U.nsmul_mem ((show AddSubgroup.zmultiples Q ≤ U from le_sup_left) (AddSubgroup.mem_zmultiples Q)) N
  let r₀ : U := ⟨R,hr⟩
  refine ⟨h,r₀,rfl,proj,fun i => base i r₀ rfl,fun i x => div i x r₀ rfl,zero,?_⟩
  intro K _ _ _ _ e β coord σ root p _ _ hpN n gamma hg basis C _ P inj D param size ht hN small ρ W
  exact rankArchGeneratedSample e β coord σ root p hpN n gamma hg R Q hQ basis P inj D param size
    π ht hN small ρ W h zero r₀ rfl
#print axioms rankArchGeneratedSampling
end
end Q484.HeightFull
