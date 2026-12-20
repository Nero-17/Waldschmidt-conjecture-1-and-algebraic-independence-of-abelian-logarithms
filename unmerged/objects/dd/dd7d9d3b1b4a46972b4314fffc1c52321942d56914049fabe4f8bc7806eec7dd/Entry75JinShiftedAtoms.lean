import Q484.JointCrystal.Entry75JinKeptAtoms
import Q484.HeightFull.ChosenJinShifted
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

variable (Ds : Bool → WeierstrassCurve.Affine K) (Ms : Bool → WeierstrassCurve K)
    [∀ b, (Ms b).IsElliptic] [∀ b, (Ds b).IsElliptic]
    (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N]
    (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point)
local notation "M" => (Ms true)
local notation "D₀" => (Ds true)
local notation "B" => (Bs true)
local notation "lab" => (labs true)
local notation "φ" => (φs true)
theorem entry75JinShiftedAtoms
    (h₁ : ∀ b, (Ds b).a₁ = 0) (h₂ : ∀ b, (Ds b).a₂ = 0) (h₃ : ∀ b, (Ds b).a₃ = 0)
    (h₄ : ∀ b, (Ds b).a₄ = -(Ms b).c₄/48) (h₆ : ∀ b, (Ds b).a₆ = -(Ms b).c₆/864)
    (β : (Ds true).Point → K) (law : JetModelSlopeLaw D₀ M (centerRestrict N
      (gridModelEquiv (Ms true).toAffine D₀ (h₁ true) (h₂ true) (h₃ true) (h₄ true) (h₆ true))) β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f ((Ms true).c₄/12) = Λ.g₂) (hf₃ : f ((Ms true).c₆/216) = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : (Ds true).Point // N • P = 0} = N^2)
    {I : Type} [LinearOrder I] [Fintype I]
    {G : Type} [AddCommGroup G] (π : I → G →+ B) (R Q : G) (hQ : N • Q = R)
    {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I))
    [((Ms true).map g).IsElliptic] (W T : PowerSeries L)
    (integ : ∀ b, ‖g (Ms b).a₁‖ ≤ 1 ∧ ‖g (Ms b).a₂‖ ≤ 1 ∧ ‖g (Ms b).a₃‖ ≤ 1 ∧
      ‖g (Ms b).a₄‖ ≤ 1 ∧ ‖g (Ms b).a₆‖ ≤ 1)
    (logs : ∀ Z : B, Z ≠ 0 → ∃ z, S z ≠ 0 ∧ f (markedX (φ Z)) = Λ.weierstrassP z ∧
      f (markedY (φ Z)) = Λ.derivWeierstrassP z)
    (hw : LongWEquation ((Ms true).map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField ((Ms true).map g) W))
    {V : Type} (ix : I → V) (pt : V → L) (cut : ℕ)
    (hz : ∀ j, ‖pt (ix j)‖ ≤ ((p:ℝ)^6)⁻¹)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup ((Ms true).map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint ((Ms true).map g) W T q.val) :
    let s4 : g (Ds true).a₄ = -((Ms true).map g).c₄/48 := by rw [h₄ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g (Ds true).a₆ = -((Ms true).map g).c₆/864 := by rw [h₆ true,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g ((Ms true).map g) (h₁ true) (h₂ true) (h₃ true) s4 s6).comp (φs true).toAddMonoidHom
    Function.Injective inc →
    Nat.card {x : ((Ms true).map g).toAffine.Point // N • x = 0} = N^2 →
    (∀ j, inc (π j R) = longGroupPoint ((Ms true).map g) W T (pt (ix j))) →
    ∃ r : I → ZMod N × ZMod N,
    (∀ j, rankArchTorusRow (π j) (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) ((labs true).symm (r j)).val) ∧
    ∀ (c : PairIndex I → ZMod N) (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
      (y : Multiplicative (Fin d₀ → ZMod N)) (poles : I → B),
    let w := rankArchShift idx r c (fun _ a _ => b a) y
    let Y := fun i => curveBoxMarkedPoint lab (fun j => π j Q) i (y.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) y.toAdd)
    let Z := fun i => curveBoxMarkedPoint lab 0 i (w.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) w.toAdd)
    let poly := fun i => jetCut (jinMarkedLayer p (markedX (φ (Z i))) (markedY (φ (Z i)))
      (β (φ (Z i))) ((Ms true).c₄/12) (((w.toAdd (idx.symm .scalar)).val:K)/N) (ix i)) cut
    let marked := fun i => (p:K)^3 * markedX (φ (Y i))
    let a := fun u b j => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b j))
    let atom : CurveBoxBlock I → K :=
      Sum.elim marked (Sum.elim (a (y.toAdd ∘ idx.symm) true) (a (y.toAdd ∘ idx.symm) false))
    let approx : CurveBoxBlock I → MvPolynomial V K := Sum.elim poly
      (Sum.elim (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) true) (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) false))
    curveBoxPointKeep idx (labs false) lab (fun j => π j Q) poles y.toAdd →
    curveBoxPointKeep idx (labs false) lab 0 0 w.toAdd →
    ∀ j, localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g (atom j))
      (MvPolynomial.eval pt (MvPolynomial.map g (approx j))) := by
  intro s4 s6 inc inj size hR
  obtain ⟨h1,h2,h3,h4,h6⟩ := integ true
  obtain ⟨r,hr,rows⟩ := chosenJinShifted D₀ M (h₁ true) (h₂ true) (h₃ true) (h₄ true)
    (h₆ true) β law p f g Λ d simple zero dz hf₂ hf₃ pos cop card φ lab π R Q hQ idx W T
    h1 h2 h3 h4 h6 hw hflow ix pt cut hz D u aff d1 d2 d3 H param he inj size hR
  refine ⟨r,hr,?_⟩
  intro c b y poles w Y Z poly marked a atom approx hy hw
  have sc : w.toAdd (idx.symm .scalar) = y.toAdd (idx.symm .scalar) := by
    exact congrArg (fun z => z.1.1) (rankArchShift_split idx r c (fun _ a _ => b a) y)
  refine entry75JinKeptAtoms Ds Ms h₁ h₂ h₃ h₄ h₆ p g integ cop Bs labs
    (fun b => (φs b).toAddMonoidHom) idx r c b (fun j => π j Q) poles pt
    (by positivity) (fun _ => poly) y hy hw ?_
  intro i ny nz
  obtain ⟨z,hs,fx,fy⟩ := logs _ nz
  dsimp only [poly,Z]
  rw [sc]
  exact rows c b y i ny nz z hs fx fy
#print axioms entry75JinShiftedAtoms
end Q484.HeightGrid
