import Q484.HeightComplex.RankArchDiskLongJet
import Q484.HeightComplex.RankArchDiskBetti
import Q484.SignedFull.DirectPsiManyCoord
import Q484.SignedFull.DirectPsiManyGeneratorPoint
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Upper Q484.Main
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
theorem chosenTowerLocalCompat {F L I : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    [LinearOrder I] {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M : WeierstrassCurve F) (D : WeierstrassCurve.Affine F) [M.IsElliptic] [D.IsElliptic]
    (σ : F →+* L) [(M.map σ).IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -M.c₄/48) (h6 : D.a₆ = -M.c₆/864)
    (s4 : σ D.a₄ = -(M.map σ).c₄/48) (s6 : σ D.a₆ = -(M.map σ).c₆/864)
    (b : D.Point → F) (ix : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N D.Point ≃+ ZMod N × ZMod N) (w : Multiplicative (Fin d → ZMod N)) :
    let e := centerRestrict N (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6)
    let coord := psiManyCoord D M e b
    let inc := rankArchDiskLong D σ (M.map σ) h1 h2 h3 s4 s6
    let β := fun _ : PsiAxis I => lab
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    (∀ i, P i ≠ 0) →
    (∀ i, inc (P i) = jetPointMap M σ (jetLabelPoint e (P i))) ∧
    (∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.b₂/12) ∧
    (∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (P i)) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.a₃) := by
  intro e coord inc β P nz
  refine ⟨?_,?_,?_⟩
  · intro i
    have hT : N • P i = 0 := chosenManyGeneratorKilled β (w.toAdd ∘ ix.symm) (.inl i)
    have hv : jetLabelPoint e (P i) = (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm (P i) :=
      jetLabelPoint_val e (P i) hT
    rw [hv]
    exact rankArchDiskLongJet M D σ h1 h2 h3 h4 h6 s4 s6 (P i)
  · intro i
    simp only [coord,psiManyCoord,if_neg (nz i)]
    rfl
  · intro i
    simp only [coord,psiManyCoord,if_neg (nz i)]
    rfl
#print axioms chosenTowerLocalCompat
end Q484.Signed.Direct
