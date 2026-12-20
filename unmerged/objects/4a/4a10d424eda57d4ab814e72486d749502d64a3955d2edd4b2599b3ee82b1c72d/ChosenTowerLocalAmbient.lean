import Q484.HeightFull.ChosenTowerPhi
import Q484.HeightFull.ChosenTowerLocalDirect
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.HeightDisk Q484.CrystalFull
open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [CharZero F]
  [Algebra K F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] {A₀ : AbelianVariety K}
  (E : VectorExtension A₀) (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
  (s₀ : ∀ i, standardObject A₀ e₀ i ⟶ E.total) (c : K) (k : Fin E.degree)
  {N : ℕ} [NeZero N] (coords : killedBy N (A₀.pointsOver F) ≃+ ZMod N × ZMod N)

def chosenTowerBaseCoord (x : A₀.pointsOver F) : Fin 3 → F :=
  if h : N • x = 0 then
    chosenTowerCoord E e₀ s₀ c k ((chosenTowerLabel E e₀ coords).symm (coords ⟨x,h⟩)).val
  else 0

theorem chosenTowerBaseCoord_spec (a : ZMod N × ZMod N) :
    chosenTowerCoord E e₀ s₀ c k ((chosenTowerLabel E e₀ coords).symm a).val =
      chosenTowerBaseCoord E e₀ s₀ c k coords (coords.symm a).val := by
  unfold chosenTowerBaseCoord
  rw [dif_pos (show N • (coords.symm a).val = 0 from (coords.symm a).property)]
  change _ = chosenTowerCoord E e₀ s₀ c k ((chosenTowerLabel E e₀ coords).symm (coords (coords.symm a))).val
  rw [coords.apply_symm_apply]

variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (perm : Fin d ≃ Col I (PairIndex I))
    (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (σ : F →+* L) (n : ℕ)
    (params : MarkParam I (PairIndex I) → L) (g : F) (series : PowerSeries F)
    (c₁ t₁ : I → F) (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)

theorem chosenTowerLocalAmbientOfEq (coordinates : A₀.pointsOver F → Fin 3 → F)
    (hc : ∀ a, chosenTowerCoord E e₀ s₀ c k ((chosenTowerLabel E e₀ coords).symm a).val =
      coordinates (coords.symm a).val)
    (h : chosenTowerLocal prime perm coords coordinates root σ n params g series c₁ t₁ ok values tor) :
    chosenTowerLocal prime perm (chosenTowerLabel E e₀ coords) (chosenTowerCoord E e₀ s₀ c k)
      root σ n params g series c₁ t₁ ok values tor :=
  chosenTowerLocalDirect prime perm (chosenTowerLabel E e₀ coords) (chosenTowerCoord E e₀ s₀ c k)
    root σ n params g series c₁ t₁ ok values tor coords coordinates (chosenTowerPhi E F N)
    (chosenTowerPhiBeta E F N e₀ coords) hc h

theorem chosenTowerLocalAmbient
    (h : chosenTowerLocal prime perm coords (chosenTowerBaseCoord E e₀ s₀ c k coords)
      root σ n params g series c₁ t₁ ok values tor) :
    chosenTowerLocal prime perm (chosenTowerLabel E e₀ coords) (chosenTowerCoord E e₀ s₀ c k)
      root σ n params g series c₁ t₁ ok values tor :=
  chosenTowerLocalAmbientOfEq E e₀ s₀ c k coords prime perm root σ n params g series c₁ t₁ ok values tor
    _ (chosenTowerBaseCoord_spec E e₀ s₀ c k coords) h

#print axioms chosenTowerBaseCoord_spec
#print axioms chosenTowerLocalAmbientOfEq
#print axioms chosenTowerLocalAmbient
end
end Q484.HeightFull
