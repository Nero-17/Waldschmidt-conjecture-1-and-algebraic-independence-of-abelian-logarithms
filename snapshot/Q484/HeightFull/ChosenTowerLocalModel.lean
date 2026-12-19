import Q484.HeightFull.ChosenTowerLocalOrbit
import Q484.HeightFull.ChosenTowerLocalCompat
import Q484.HeightFull.ChosenTowerLocalArch
open Q484.HeightFull Q484.Main WeierstrassCurve.Affine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
theorem chosenTowerLocalModel {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L] [DecidableEq K]
    {I : Type} [LinearOrder I] [Fintype I] (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K) {N : ℕ}
    [M.IsElliptic] [D₀.IsElliptic] (b₀ : D₀.Point → K)
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair) {S : ℂ → ℂ}
    (u : ℂ →+ (D₀.map f).Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 → u w = 0) (onto : Function.Surjective u)
    [NeZero N] {d₀ : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (lab : killedBy N D₀.Point ≃+ ZMod N × ZMod N)
    (w : Multiplicative (Fin d₀ → ZMod N)) [(M.map g).IsElliptic]
    (s4 : g D₀.a₄ = -(M.map g).c₄/48) (s6 : g D₀.a₆ = -(M.map g).c₆/864) :
    let e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.Point := centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6)
    let coord : D₀.Point → Fin 3 → K := psiManyCoord D₀ M e b₀
    let inc : D₀.Point →+ (M.map g).toAffine.Point := rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6
    let β := fun _ : PsiAxis I => lab
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ ix.symm) (.inl i)
    (∀ i, P i ≠ 0) →
    (∀ i, inc (P i) = jetPointMap M g (jetLabelPoint e (P i))) ∧
    (∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.b₂/12) ∧
    (∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (P i)) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.a₃) ∧
    (∀ i, ∃ z : ℂ, S z ≠ 0 ∧ f (coord (P i) 1) = Λ.weierstrassP z ∧
      f (coord (P i) 2) = Λ.derivWeierstrassP z) := by
  intro e coord inc β P nz
  have base := chosenTowerLocalCompat M D₀ g a1 a2 a3 a4 a6 s4 s6 b₀ ix lab w nz
  have compat := base.1
  have ex := base.2.1
  have ey := base.2.2
  have arch := chosenTowerLocalArchTorsion D₀ f Λ u aff zeroes onto M.toAffine a1 a2 a3 a4 a6 P
    (fun i => chosenManyGeneratorKilled β (w.toAdd ∘ ix.symm) (.inl i)) nz coord ex ey
  exact ⟨compat,ex,ey,arch⟩
#print axioms chosenTowerLocalModel
end Q484.Signed.Direct
