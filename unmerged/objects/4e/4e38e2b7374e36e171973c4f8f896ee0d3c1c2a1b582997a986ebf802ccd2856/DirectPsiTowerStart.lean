import Q484.HeightFull.ChosenTowerOrbitMove
import Q484.HeightFull.ChosenTowerLocalJet
import Q484.HeightFull.ChosenTowerLocalBase
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Height Q484.Crystal Q484.Upper
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {B G I : Type} [AddCommGroup B] [AddCommGroup G] [LinearOrder I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 1400000
theorem directPsiTowerStart (E : WeierstrassCurve K) [E.IsElliptic] (W Z : PowerSeries K)
    (D : AddSubgroup E.toAffine.Point) (param : parameterDisk p K ≃+ D)
    (hp : ∀ q : parameterDisk p K, (param q).val = longGroupPoint E W Z q.val)
    (P : B →+ E.toAffine.Point) (π : I → G →+ B) (R Q : G) (n : ℕ) (hQ : N • Q = R)
    (e : Fin d ≃ Col I (PairIndex I)) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)

    (hs : ∀ (y : Multiplicative (Fin d → ZMod N)) (i : I),
      rankArchTorusRow (π i) (D.comap P) (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) =
        QuotientAddGroup.mk' (D.comap P) (chosenGeneratorBase lab
          ((rankArchShift e r c (fun _ a _ => f a) y).toAdd ∘ e.symm) (.inl i)))
    {F : Type} [Field F] [CharZero F] [Fintype I] (coordinates : B → Fin 3 → F)
    (root : ZMod N → F) (σ : F →+* K) (g : F)
    (z : MarkParam I (PairIndex I) → K) (hN : ¬ p ∣ N)
    (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹)
    (hR : ∀ i, P (π i R) = longGroupPoint E W Z (z (.inl (.inl (i,0)))))
    (y : Multiplicative (Fin d → ZMod N)) :
    let w := rankArchShift e r c (fun _ a _ => f a) y
    let T := fun i : I => chosenGeneratorBase lab (w.toAdd ∘ e.symm) (.inl i)
    let a := orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)
    let x := chosenManyGeneratorPoint e (fun _ : PsiAxis I => lab) (fun _ => coordinates) root w
    let u := chosenShiftBase x σ n z
    let X := fun i => initialX (σ (coordinates (T i) 1)) (σ (coordinates (T i) 2)) (σ (coordinates (T i) 0)) (σ g)
    let Y := fun i => initialY (σ (coordinates (T i) 1)) (σ (coordinates (T i) 2)) (σ (coordinates (T i) 0)) (σ g)
    let b := fun i => initialB (σ (coordinates (T i) 1)) (σ (coordinates (T i) 2)) (σ (coordinates (T i) 0)) (σ g)
    (∀ i, HJet (X i) (Y i) (b i) (σ g)) ∧
    (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X i 0,Y i 0] r) ∧
    (∀ i r, ‖u i r‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    ∀ i, P (π i a) = P (T i) + longGroupPoint E W Z (u i 0) := by
  intro w T a x u X Y b
  obtain ⟨_,jet,start⟩ := chosenTowerLocalJet e lab coordinates root σ g w
  obtain ⟨hu,he,_⟩ := chosenTowerLocalBase p hN e lab coordinates root σ n z hz w
  refine ⟨jet,start,hu,?_⟩
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine chosenTowerOrbitMove p E W Z D param hp P π R (n • Q) n
    (by rw [smul_comm N n Q,hQ]) e lab basis r c f y (fun i => z (.inl (.inl (i,0)))) u
    (hs y) ?_ (fun i => hu i 0) hR (fun i => he i 0)
  intro i
  exact (hz (.inl (i,0))).trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hp1 (by decide : 6 ≤ 39)))
#print axioms directPsiTowerStart
end Q484.Signed.Direct
