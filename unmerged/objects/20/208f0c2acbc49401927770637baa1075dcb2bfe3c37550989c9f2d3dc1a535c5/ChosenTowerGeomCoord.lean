import Q484.HeightFull.RankArchGeneratedGeom
import Q484.HeightFull.RankStopTowerProj
import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightFull.ChosenTowerLocalInvariant
import Q484.HeightFull.ChosenTowerLocalAssemble
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem rankArchGeneratedGeomCoord {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates coordinates' : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (D : PowerSeries K) (H : AddSubgroup B)
    (proj : I → (Fin d → ZMod N) → B ⧸ H)
    (actual : PairIndex I → (Fin d → ZMod N) → K)
    (hc : ∀ x, N • x = 0 → coordinates x = coordinates' x)
    (h : rankArchGeneratedGeom p e lab coordinates roots σ n z g series c t ok values D H proj actual) :
    rankArchGeneratedGeom p e lab coordinates' roots σ n z g series c t ok values D H proj actual := by
  let β := fun _ : PsiAxis I => lab
  let root := fun a => ((roots a).val.toMul : F)
  have he (w : Multiplicative (Fin d → ZMod N)) (i : PsiAxis I) :
      coordinates (chosenManyGeneratorBase β (w.toAdd ∘ e.symm) i) =
        coordinates' (chosenManyGeneratorBase β (w.toAdd ∘ e.symm) i) :=
    hc _ (chosenManyGeneratorKilled β _ _)
  have hx (w : Multiplicative (Fin d → ZMod N)) :
      chosenManyGeneratorPoint e β (fun _ => coordinates) root w =
        chosenManyGeneratorPoint e β (fun _ => coordinates') root w := by
    funext j
    rcases j with _ | (⟨i,r⟩ | _)
    · rfl
    · exact congrFun (he w i) r
    · rfl
  intro shift hscalar hs y hy
  have h₀ := h shift hscalar hs y hy
  refine ⟨?_,h₀.2⟩
  intro i r
  have hr := h₀.1 i r
  dsimp only at hr ⊢
  simp only [β,root] at hx he
  simp only [hx,he] at hr
  exact hr
#print axioms rankArchGeneratedGeomCoord
end Q484.Signed.Direct
