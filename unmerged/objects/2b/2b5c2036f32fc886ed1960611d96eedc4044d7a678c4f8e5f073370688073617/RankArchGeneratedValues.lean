import Q484.HeightFull.RankArchGeneratedJoint
import Q484.HeightFull.RankArchGeneratedDisk
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchGeneratedValues (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {C : Type} [AddCommGroup C] (P : B →+ C) (inj : Function.Injective P)
    (D : AddSubgroup C) (param : Q484.HeightDisk.parameterDisk p K ≃+ D)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (π : I → G →+ B)
    (ht : ∀ (a : Row × Cent) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N) (small : ∀ i, π i R ∈ D.comap P)
    (ρ : J → G → F)
    {E : Type} [AddCommGroup E]
    (W : J → E → K)
    : let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
      let H := D.comap P
      ∀ (h : I → U →+ E)
        (zero : ∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0)
        (r₀ : U) (_ : r₀.val = R),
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
        (if hg : g ∈ U then V j ⟨g,hg⟩ else 0) = σ (ρ j g) := by
  intro U H h zero r₀ hr₀ V laws axis
  let V' := fun j : J => fun g : G => if hg : g ∈ U then V j ⟨g,hg⟩ else 0
  have ev (j : J) (x : U) : V' j x.val = V j x := dif_pos x.property
  refine rankArchGeneratedJoint e β coord σ root p hpN n gamma hg R Q hQ basis P inj D param
    size π ht hN small ρ V' ?_ axis ?_
  · intro a ha out j good
    obtain ⟨nz,mul,u,hu,eq⟩ := laws a ha out j
    refine ⟨?_,?_,u,hu,?_⟩
    · intro x hx
      rw [ev]
      exact nz x hx
    · intro x y hx hy hxy
      rw [ev,ev,ev]
      exact mul x y hx hy hxy
    · have er : V' j (R + u.val) = V j (r₀ + u) := by
        rw [← hr₀]
        exact ev j (r₀ + u)
      rw [er,ev]
      exact eq
  · intro b j a ha _
    have hp : π j.val.1 (basis.symm (0,b)).val = 0 := by
      rw [ht]
      change (β.symm 0).val = 0
      rw [map_zero]
      rfl
    obtain ⟨hm,eq⟩ := rankArchGeneratedInvariant N (π j.val.1) Q (h j.val.1)
      (zero j.val.1) ⟨a,ha⟩ _ (basis.symm (0,b)).property hp
    exact (ev j ⟨_,hm⟩).trans ((congrArg (W j) eq).trans (ev j ⟨a,ha⟩).symm)
#print axioms rankArchGeneratedValues
end
end Q484.HeightGrid
