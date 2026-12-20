import Q484.JointCrystal.Entry75JinShiftedAtoms
import Q484.JointCrystal.Entry75JinAtomicDeletedTorsion

namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

section
variable {K I : Type} [NormedField K] [CharZero K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)

noncomputable def entry75JinAtomicPure (Q : I → Bs true) (y : Multiplicative (Fin d → ZMod N)) :
    CurveBoxBlock I → K :=
  let Y := fun i => curveBoxMarkedPoint (labs true) Q i (y.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) y.toAdd)
  let marked := fun i => (p:K)^3 * markedX (φs true (Y i))
  let a := fun u b j => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b j))
  Sum.elim marked (Sum.elim (a (y.toAdd ∘ idx.symm) true) (a (y.toAdd ∘ idx.symm) false))

noncomputable def entry75JinAtomicApprox {V : Type} (β : (Ds true).Point → K)
    (g₂ : K) (ix : I → V) (cut : ℕ) (w : Multiplicative (Fin d → ZMod N)) :
    CurveBoxBlock I → MvPolynomial V K :=
  let Z := fun i => curveBoxMarkedPoint (labs true) 0 i (w.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) w.toAdd)
  let poly := fun i => jetCut (jinMarkedLayer p (markedX (φs true (Z i))) (markedY (φs true (Z i)))
      (β (φs true (Z i))) g₂ (((w.toAdd (idx.symm .scalar)).val:K)/N) (ix i)) cut
  let a := fun u b j => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b j))
  Sum.elim poly (Sum.elim (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) true)
    (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) false))
end

theorem entry75JinShiftedDeleted {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] {W U K V : Type} [NormedField K] [CharZero K] [DecidableEq K]
      (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
      (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
      (φs : ∀ b, Bs b ≃+ (Ds b).Point) (p : ℕ) (Q poles : I → Bs true)
      (β : (Ds true).Point → K) (g₂ : K) (ix : I → V) (cut : ℕ)
      {L : W → Type} [∀ v, NormedField (L v)]
      (g : ∀ v, K →+* L v) (pt : ∀ v, V → L v)
      (shift : W → Equiv.Perm G),
      let pure := entry75JinAtomicPure Ds Bs labs φs idx p Q
      let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut
      let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
      (∀ v (y : G), curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd →
        curveBoxPointKeep idx (labs false) (labs true) 0 0 (shift v y).toAdd →
        ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) →
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  filter_upwards [entry75JinAtomicDeletedTorsion idx 0] with m run
  intro k hk N R G _ W U K V _ _ _ Ds Bs _ labs φs p Q poles β g₂ ix cut L _ g pt shift pure approx δ h
  obtain ⟨except,keep,size⟩ := run k hk (U:=U) Multiplicative.toAdd shift (labs false)
    (labs true) Q poles (fun _ _ _ _ => ∅) (by simp)
  exact ⟨except,fun v u y hy => h v y (keep v u y hy).1 (keep v u y hy).2.1,size⟩

#print axioms entry75JinShiftedDeleted
open PowerSeries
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
theorem entry75JinShiftedUniform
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
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField ((Ms true).map g) W))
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
    curveBoxPointKeep idx (labs false) lab (fun j => π j Q) poles y.toAdd →
    curveBoxPointKeep idx (labs false) lab 0 0 w.toAdd →
    ∀ j, localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g (entry75JinAtomicPure Ds Bs labs φs idx p (fun i => π i Q) y j))
      (MvPolynomial.eval pt (MvPolynomial.map g
        (entry75JinAtomicApprox Ds Bs labs φs idx p β ((Ms true).c₄/12) ix cut w j))) := by
  intro s4 s6 inc inj size hR
  obtain ⟨r,hr,run⟩ := entry75JinShiftedAtoms Ds Ms Bs labs φs h₁ h₂ h₃ h₄ h₆ β law p f g Λ d
    simple zero dz hf₂ hf₃ pos cop card π R Q hQ idx W T integ logs hw hflow ix pt cut hz D u aff
    d1 d2 d3 H param he inj size hR
  exact ⟨r,hr,fun c b y poles => run c b y poles⟩

#print axioms entry75JinShiftedUniform
end Q484.HeightGrid



