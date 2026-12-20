import Q484.HeightFull.ChosenTowerLocalArch
import Q484.HeightFull.ChosenTowerAssembleCompat
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.CrystalFull Q484.Upper Q484.Main
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
theorem chosenTowerActualFirst {F L I : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    [LinearOrder I] {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (M : WeierstrassCurve F) (D : WeierstrassCurve.Affine F) [M.IsElliptic] [D.IsElliptic]
    (σ : F →+* L) [(M.map σ).IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -M.c₄/48) (h6 : D.a₆ = -M.c₆/864)
    (s4 : σ D.a₄ = -(M.map σ).c₄/48) (s6 : σ D.a₆ = -(M.map σ).c₆/864)
    (b : D.Point → F) (ix : Fin d ≃ Col I (PairIndex I))
    {B : Type} [AddCommGroup B] (φ : B ≃+ D.Point)
    (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (f : F →+* ℂ) (Λ : PeriodPair) {S : ℂ → ℂ} (u : ℂ →+ (D.map f).Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 → u w = 0) (onto : Function.Surjective u) (w : Multiplicative (Fin d → ZMod N)) :
    let e := centerRestrict N (gridModelEquiv M.toAffine D h1 h2 h3 h4 h6)
    let coord := psiManyCoord D M e b
    let inc := rankArchDiskLong D σ (M.map σ) h1 h2 h3 s4 s6
    let lab' := (centerRestrict N φ).symm.trans lab
    let β := fun _ : PsiAxis I => lab
    let β' := fun _ : PsiAxis I => lab'
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    let P' := fun i : I => chosenManyGeneratorBase β' (w.toAdd ∘ ix.symm) (.inl i)
    ∀ (coordinates : B → Fin 3 → F),
    (∀ T : killedBy N B, coordinates T.val = coord (φ T.val)) →
    ∀ {H : Type} [AddCommGroup H] (proj : B →+ H) (target : I → H),
    (∀ j : PairIndex I, target j.val.1 ≠ 0) →
    (∀ i, target i = proj (P i)) →
    (∀ i, inc (φ (P i)) = jetPointMap M σ (jetLabelPoint e (φ (P i)))) ∧
    (∀ i, P i ≠ 0) ∧
    (∀ i, coordinates (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.b₂/12) ∧
    (∀ i, coordinates (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (φ (P i))) false + M.a₃) ∧
    (∀ i, ∃ z : ℂ, S z ≠ 0 ∧ f (coordinates (P i) 1) = Λ.weierstrassP z ∧
      f (coordinates (P i) 2) = Λ.derivWeierstrassP z) := by
  intro e coord inc lab' β β' P P' coordinates hc H _ proj target nz hs
  have hn (i : I) : P i ≠ 0 := by
    intro h
    exact nz ⟨(i,i),le_rfl⟩ ((hs i).trans ((congrArg proj h).trans (map_zero proj)))
  obtain ⟨_,hp,hcoord,hn',hcompat,ex,ey⟩ :=
    chosenTowerAssembleCompat M D σ h1 h2 h3 h4 h6 s4 s6 b ix φ lab (fun _ => 1) w coordinates hc hn
  have arch := chosenTowerLocalArchTorsion D f Λ u aff zeroes onto M.toAffine h1 h2 h3 h4 h6
    P' (fun i => chosenManyGeneratorKilled β' (w.toAdd ∘ ix.symm) (.inl i)) hn' coord ex ey
  refine ⟨?_,hn,?_,?_,?_⟩
  · intro i
    rw [hp i]
    exact hcompat i
  · intro i
    rw [hcoord i,hp i]
    exact ex i
  · intro i
    rw [hcoord i,hp i]
    exact ey i
  · intro i
    rw [hcoord i]
    exact arch i
#print axioms chosenTowerActualFirst
end Q484.Signed.Direct
