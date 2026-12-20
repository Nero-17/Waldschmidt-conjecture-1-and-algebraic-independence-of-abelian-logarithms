import Q484.HeightFull.ChosenJinMove
import Q484.HeightFull.ChosenJinLabel
import Q484.JointCrystal.Entry75JinMarkedAbscissa
import Q484.JointCrystal.Entry75JinMarkedCut
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
theorem chosenJinAbscissa (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (β : D₀.Point → K) (law : JetModelSlopeLaw D₀ M (centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6)) β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f (M.c₄/12) = Λ.g₂) (hf₃ : f (M.c₆/216) = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.Point // N • P = 0} = N^2)
    {B G : Type} [AddCommGroup B] [AddCommGroup G]
    (φ : B ≃+ D₀.Point) (π : G →+ B) (R Q : G) (P : B) (n : ℕ)
    (kill : N • P = 0) (nz : φ P ≠ 0) (hy : φ (π Q) ≠ 0)
    (hQ : N • Q = n • R)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type}  (i : V) (pt : V → L) (cut : ℕ)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f (markedX (φ P)) = Λ.weierstrassP z) (fy : f (markedY (φ P)) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    rankArchTorusRow π (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) P →
    inc (π R) = longGroupPoint (M.map g) W T (pt i) →
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((p:K)^3 * markedX (φ (π Q))))
      (MvPolynomial.eval pt (MvPolynomial.map g (jetCut (jinMarkedLayer p
        (markedX (φ P)) (markedY (φ P)) (β (φ P)) (M.c₄/12) ((n:K)/N) i) cut))) := by
  intro s4 s6 inc hshift hR
  obtain ⟨hq,mv⟩ := chosenJinMove p cop n g pt i hz (M.map g) W T H param he inc π R Q P kill hQ hshift hR
  have hk : N • φ P = 0 := by rw [← map_nsmul,kill,map_zero]
  obtain ⟨ex,ey⟩ := chosenJinLabel M D₀ a1 a2 a3 a4 a6 (φ P) hk nz
  obtain ⟨my,mx,_⟩ := chosenJinActual M D₀ a1 a2 a3 a4 a6 g s4 s6 φ (π Q) hy
  have mt := chosenJinTorsion M D₀ a1 a2 a3 a4 a6 g s4 s6 φ P kill
  rw [← mx]
  refine entry75JinMarkedNormalized D₀ M _ β law p f g Λ d simple zero dz hf₂ hf₃
    pos cop card (φ P) hk nz _ _ ex ey W T h1 h2 h3 h4 h6 hw hflow ((n:K)/N) i pt cut
    hq z hs fx fy D u aff d1 d2 d3 _ ?_
  exact my.trans (mv.trans (congrArg (· + _) mt.symm))
#print axioms chosenJinAbscissa
end Q484.HeightGrid
