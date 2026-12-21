import Q484.HeightFull.ChosenJinBox
import Q484.HeightFull.ChosenJinShift
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
theorem chosenJinShifted (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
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
    {G : Type} [AddCommGroup G] (π : I → G →+ B) (R Q : G) (hQ : N • Q = R)
    {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type} (ix : I → V) (pt : V → L) (cut : ℕ)
    (hz : ∀ j, ‖pt (ix j)‖ ≤ ((p:ℝ)^6)⁻¹)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    Function.Injective inc →
    Nat.card {x : (M.map g).toAffine.Point // N • x = 0} = N^2 →
    (∀ j, inc (π j R) = longGroupPoint (M.map g) W T (pt (ix j))) →
    ∃ r : I → ZMod N × ZMod N,
    (∀ j, rankArchTorusRow (π j) (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) (lab.symm (r j)).val) ∧
    ∀ (c : PairIndex I → ZMod N) (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
      (y : Multiplicative (Fin d₀ → ZMod N)) (j : I),
    let shift := rankArchShift idx r c (fun _ a _ => b a)
    let a := y.toAdd (idx.symm .scalar)
    let Y := curveBoxMarkedPoint lab (fun j => π j Q) j a (curveBoxPair idx (.inl j) y.toAdd)
    let Z := curveBoxMarkedPoint lab 0 j a (curveBoxPair idx (.inl j) (shift y).toAdd)
    Y ≠ 0 → Z ≠ 0 → ∀ z : ℂ, S z ≠ 0 →
    f (markedX (φ Z)) = Λ.weierstrassP z → f (markedY (φ Z)) = Λ.derivWeierstrassP z →
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((p:K)^3 * markedX (φ Y)))
      (MvPolynomial.eval pt (MvPolynomial.map g (jetCut (jinMarkedLayer p
        (markedX (φ Z)) (markedY (φ Z)) (β (φ Z)) (M.c₄/12) ((a.val:K)/N) (ix j)) cut))) := by
  intro s4 s6 inc inj size hR
  have small (j : I) : π j R ∈ H.comap inc := by
    change inc (π j R) ∈ H
    rw [hR,← he ⟨pt (ix j), hz j⟩]
    exact (param _).property
  obtain ⟨r,hr,rows⟩ := chosenJinShift idx lab p cop 1 inc inj H param size π R Q
    (by rw [one_smul,hQ]) small
  refine ⟨r,hr,?_⟩
  intro c b y j shift a Y Z hy nz z hs fx fy
  let w := curveBoxPair idx (.inl j) (shift y).toAdd
  have ez : Z = curveBoxTorsion lab (-w) := by
    unfold Z curveBoxMarkedPoint
    rw [Pi.zero_apply,smul_zero,zero_add]
  have hshift : QuotientAddGroup.mk' (H.comap inc) Y = QuotientAddGroup.mk' (H.comap inc) Z :=
    (rows c b y j).2.2
  rw [ez] at hshift nz fx fy ⊢
  simpa only [Nat.mul_one] using chosenJinBox D₀ M a1 a2 a3 a4 a6 β law p f g Λ d simple zero dz
    hf₂ hf₃ pos cop card φ lab (fun j => π j R) (fun j => π j Q) j a (curveBoxPair idx (.inl j) y.toAdd)
    w 1 nz hy (by rw [← map_nsmul,hQ,one_smul]) W T h1 h2 h3 h4 h6 hw hflow
    (ix j) pt cut (hz j) z hs fx fy D u aff d1 d2 d3 H param he hshift (hR j)
#print axioms chosenJinShifted
end Q484.HeightGrid
