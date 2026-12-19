import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightComplex.RankJetMatch

namespace Q484.Signed.Direct
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection
open Q484.HeightGrid Q484.HeightDisk
open scoped Classical
variable {I G E F K : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup E]
    [Field F] [NormedField K] [CharZero K] {N : ℕ} [NeZero N]
local notation "J" => PairIndex I

theorem chosenTowerLocalH (σ : F →+* K) (M : PowerSeries K) (g₂ : F)
    (x y β : E → F) (q : I → K) (P : I → E) (u : I → Fin 3 → K)
    (hx : ∀ i, u i 0 = σ (x (P i))) (hy : ∀ i, u i 1 = σ (y (P i)))
    (hb : ∀ i, u i 2 = σ (β (P i))) :
    let W := fun (j : J) (a : E) =>
      hValue (initialH M (σ (x a)) (σ (y a)) (σ (β a)) (σ g₂)) (q j.val.2)
    ∀ j : J, W j (P j.val.1) =
      hValue (initialH M (u j.val.1 0) (u j.val.1 1) (u j.val.1 2) (σ g₂)) (q j.val.2) := by
  intro W j
  rw [hx,hy,hb]

theorem chosenTowerLocalHOrbit (n : ℕ) (Q : G)
    (basis : killedBy N G ≃+ TorsionCoords I N) (a : Col I J → ZMod N)
    (σ : F →+* K) (M : PowerSeries K) (g₂ : F)
    (x y β : E → F) (q : I → K) (u : I → Fin 3 → K) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let g := orbitMarkedPoint (n • Q) basis a
    ∀ h : I → U →+ E,
    let P := fun i => h i ⟨g,rankArchOrbitMem n Q basis a⟩
    let W := fun (j : J) (b : E) =>
      hValue (initialH M (σ (x b)) (σ (y b)) (σ (β b)) (σ g₂)) (q j.val.2)
    (∀ i, u i 0 = σ (x (P i))) → (∀ i, u i 1 = σ (y (P i))) →
    (∀ i, u i 2 = σ (β (P i))) →
    ∀ j : J, (if hg : g ∈ U then W j (h j.val.1 ⟨g,hg⟩) else 0) =
      hValue (initialH M (u j.val.1 0) (u j.val.1 1) (u j.val.1 2) (σ g₂)) (q j.val.2) := by
  intro U g h P W hx hy hb j
  rw [dif_pos (show g ∈ U from rankArchOrbitMem n Q basis a)]
  exact chosenTowerLocalH σ M g₂ x y β q P u hx hy hb j

#print axioms chosenTowerLocalH
#print axioms chosenTowerLocalHOrbit
end Q484.Signed.Direct
