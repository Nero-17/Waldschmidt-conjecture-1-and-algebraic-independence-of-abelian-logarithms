import Q484.HeightFull.ChosenJinAbscissa
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
theorem chosenJinBox (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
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
    {B I : Type} [AddCommGroup B] [LinearOrder I] [Fintype I]
    (φ : B ≃+ D₀.Point) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (R Q : I → B) (j : I) (a : ZMod N) (v w : Fin 2 → ZMod N) (n : ℕ)
    (nz : curveBoxTorsion lab (-w) ≠ 0) (hy : curveBoxMarkedPoint lab Q j a v ≠ 0)
    (hQ : N • Q j = n • R j)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type}  (i : V) (pt : V → L) (cut : ℕ)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f (markedX (φ (curveBoxTorsion lab (-w)))) = Λ.weierstrassP z) (fy : f (markedY (φ (curveBoxTorsion lab (-w)))) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    QuotientAddGroup.mk' (H.comap inc) (curveBoxMarkedPoint lab Q j a v) =
      QuotientAddGroup.mk' (H.comap inc) (curveBoxTorsion lab (-w)) →
    inc (R j) = longGroupPoint (M.map g) W T (pt i) →
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((p:K)^3 * markedX (φ (curveBoxMarkedPoint lab Q j a v))))
      (MvPolynomial.eval pt (MvPolynomial.map g (jetCut (jinMarkedLayer p
        (markedX (φ (curveBoxTorsion lab (-w)))) (markedY (φ (curveBoxTorsion lab (-w)))) (β (φ (curveBoxTorsion lab (-w)))) (M.c₄/12) (((a.val*n:ℕ):K)/N) i) cut))) := by
  intro s4 s6 inc hshift hR
  have kill : N • curveBoxTorsion lab (-w) = 0 := (lab.symm _).property
  have hrow : N • curveBoxMarkedPoint lab Q j a v = (a.val*n) • R j := by
    have hk : N • curveBoxTorsion lab (-v) = 0 := (lab.symm _).property
    rw [curveBoxMarkedPoint,smul_add,hk,add_zero,smul_comm N a.val,hQ,mul_smul]
  exact chosenJinAbscissa D₀ M a1 a2 a3 a4 a6 β law p f g Λ d simple zero dz hf₂ hf₃
    pos cop card φ (AddMonoidHom.id B) (R j) (curveBoxMarkedPoint lab Q j a v)
    (curveBoxTorsion lab (-w)) (a.val*n) kill ((map_ne_zero_iff φ φ.injective).mpr nz)
    ((map_ne_zero_iff φ φ.injective).mpr hy) hrow W T h1 h2 h3 h4 h6 hw hflow i pt cut hz
    z hs fx fy D u aff d1 d2 d3 H param he hshift hR
#print axioms chosenJinBox
end Q484.HeightGrid
