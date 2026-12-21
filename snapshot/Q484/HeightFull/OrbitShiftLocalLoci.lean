import Q484.HeightFull.OrbitShiftLocal
import Q484.HeightFull.OrbitShiftBallRate
import Q484.HeightFull.OrbitShiftDeep
import Q484.HeightFull.OrbitShiftArch
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

include row in
theorem orbitShiftLocalLoci {L : Type}
    (ht : Function.Injective t) (recv : Finset L) (bad : L → Finset Rows) 
    (c : ℕ) 
    {K : L → Type} [∀ l, NormedField (K l)] [∀ l, IsUltrametricDist (K l)]
    [∀ l, CharZero (K l)] [∀ l, DecidableEq (K l)]
    (curve : ∀ l, WeierstrassCurve.Affine (K l)) [∀ l, (curve l).IsElliptic]
    (h₁ : ∀ l, (curve l).a₁ = 0) (h₂ : ∀ l, (curve l).a₂ = 0) (h₃ : ∀ l, (curve l).a₃ = 0)
    (ha : ∀ l, ‖(curve l).a₄‖ ≤ 1) (hb : ∀ l, ‖(curve l).a₆‖ ≤ 1)
    (emb : ∀ l, B →+ (curve l).Point) (inj : ∀ l, Function.Injective (emb l))
    (poles : J → Finset B) (hg : (∑ j, (poles j).card) ≤ c)
    (same : ∀ l ∉ recv, bad l = orbitShiftLocalBad e Q basis β p t (curve l) (emb l) poles) :
    ∃ loci : L → Rows → J → Finset A,
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) := by
  let H := fun l => (deepFormalSubgroup (curve l) (h₁ l) (h₂ l) (h₃ l) (ha l) (hb l) N).comap (emb l)
  have hN (l) : ∀ z ∈ H l, N • z = 0 → z = 0 := by
    intro z hz he
    apply inj l
    rw [map_zero]
    exact deepFormal_no_torsion (curve l) (h₁ l) (h₂ l) (h₃ l) (ha l) (hb l) N _ hz
      (by rw [← map_nsmul,he,map_zero])
  have cover (l) (hl : l ∉ recv) (z : Rows) (hz : z ∈ bad l) :
      ∃ j, ∃ r ∈ poles j, orbitShiftActual e Q basis β p t z j - r ∈ H l := by
    rw [same l hl] at hz
    obtain ⟨j,r,hr',hs⟩ := orbitShiftLocalCover e Q basis β p t (curve l) (emb l) poles z hz
    refine ⟨j,r,hr',?_⟩
    by_contra hn
    obtain ⟨ne,le⟩ := deepFormal_log (curve l) (h₁ l) (h₂ l) (h₃ l) (ha l) (hb l) N
      (emb l (orbitShiftActual e Q basis β p t z j - r)) hn
    exact hs.elim ne le.not_gt
  choose f hf ho using fun l hl x => orbitShiftBallLoci e Q basis β b p t row ht x
    (H l) (hN l) poles _ (cover l hl)
  refine ⟨fun l => if hl : l ∉ recv then f l hl else (fun _ _ => ∅),?_,?_⟩
  · intro l hl x
    simp only [dif_pos hl]
    exact (hf l hl x).trans hg
  · intro l hl x y hy hz hh
    simp only [dif_pos hl]
    exact ho l hl x y hy hz hh

end
#print axioms orbitShiftLocalLoci
end Q484.Height
