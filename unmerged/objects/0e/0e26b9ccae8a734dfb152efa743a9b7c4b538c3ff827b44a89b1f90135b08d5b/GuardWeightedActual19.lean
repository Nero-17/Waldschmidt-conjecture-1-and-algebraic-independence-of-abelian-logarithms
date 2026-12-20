import Q484.Crystal.GuardActual19
import Q484.SignedDirection.UnifiedGuardWeighted
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
inductive GuardInvSource19 (p cut : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {V : Type} (g : K →+* L) (pt : V → L) : K → MvPolynomial V K → Prop where
  | actual (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (β : D₀.Point → K) (law : JetModelSlopeLaw D₀ M (centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6)) β)
    
    (f : K →+* ℂ)  (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f (M.c₄/12) = Λ.g₂) (hf₃ : f (M.c₆/216) = Λ.g₃)
    (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.Point // N • P = 0} = N^2)
    {B G : Type} [AddCommGroup B] [AddCommGroup G]
    (φ : B ≃+ D₀.Point) (π : G →+ B) (R Q : G) (P : B) (n : ℕ)
    (kill : N • P = 0) (nz : φ P ≠ 0) (hy : φ (π Q) ≠ 0)
    (hQ : N • Q = n • R)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (i : V) (a : ℚ) (ha : a ≠ 0) (hsmall : ‖(a : ℚ_[p])‖ ≤ ((p:ℝ)^25)⁻¹)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^39)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f (markedX (φ P)) = Λ.weierstrassP z) (fy : f (markedY (φ P)) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val)  (shift :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    rankArchTorusRow π (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) P ) (move :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    inc (π R) = longGroupPoint (M.map g) W T (pt i) ) :
    GuardInvSource19 p cut g pt
      (((markedX (φ (π Q))) - (algebraMap ℚ K a)⁻¹)⁻¹)
      (unifiedInvTotal p (algebraMap ℚ K a) (fun j : Fin (cut+1) => jinMarkedLayer p
        (markedX (φ P)) (markedY (φ P)) (β (φ P)) (M.c₄/12) ((n:K)/N) i j.val))

theorem GuardInvSource19.pair {p cut : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {V : Type} {g : K →+* L} {pt : V → L} {x : K} {Q : MvPolynomial V K}
    (h : GuardInvSource19 p cut g pt x Q) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g x) (MvPolynomial.eval pt (MvPolynomial.map g Q)) := by
  cases h with
  | actual D₀ M a1 a2 a3 a4 a6 β law f Λ d simple zero dz hf₂ hf₃ cop card φ π R Q P n kill nz hy hQ W T h1 h2 h3 h4 h6 hw hflow i a ha hsmall hz z hs fx fy D u aff d1 d2 d3 H param he shift move =>
    exact guardActual19 D₀ M a1 a2 a3 a4 a6 β law p f g Λ d simple zero dz hf₂ hf₃
      cop card φ π R Q P n kill nz hy hQ W T h1 h2 h3 h4 h6 hw hflow
      i pt cut a ha hsmall hz z hs fx fy D u aff d1 d2 d3 H param he shift move
end Q484.HeightGrid
namespace Q484.HeightGrid
open Q484.Katz Q484.Height Q484.Height.MarkedProjection Q484.Tensor Q484.Smooth MvPolynomial NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1500000
theorem guardWeightedActual19 {I F V L S D U : Type} {J : I → Type}
    [NormedField F] [NumberField F] [DecidableEq F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] (q cut : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (ok : S → Prop) (v : S → Values (F:=F) J)
    (a : S → GuardCoords J (MvPolynomial V F)) (g : D → F →+* L) (pt : D → V → L)
    (shift : D → Equiv.Perm S) (except : D → U → Finset S)
    {Term : Type} {n : ℕ} (support : U → (Fin n → ℕ) → Finset Term)
    (coeff : U → (Fin n → ℕ) → Term → F)
    (words : U → (Fin n → ℕ) → Term → List (Unit × P J))
    {r order b : ℕ} (hq : 0 < q)
    (hc : ∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k,
      IdealClears (Ideal.span {(b:𝓞 F)}) (coeff u k t))
    (hl : ∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (h : ∀ d u s, s ∉ except d u →
      let R := fun (n : ℕ) z Q => localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
        ((q:L)^n * g d z) (eval (pt d) (MvPolynomial.map (g d) Q))
      let A := a (shift d s)
      ok s ∧ R (0:ℕ) (v s).X A.X ∧ (∀ i, R 3 ((v s).B i) (A.B i)) ∧
      (∀ i, R 3 ((v s).W i) (A.W i)) ∧ (∀ i, R 6 ((v s).W' i) (A.W' i)) ∧
      (∀ i j, GuardInvSource19 q cut (g d) (pt d) ((v s).W i - (v s).U i j)⁻¹ (A.inv i j)) ∧
      (∀ i j, R 0 ((v s).Y i j) (A.Y i j)) ∧
      ∀ i j, R 0 ((v s).Y i j)⁻¹ (A.Yinv i j)) :
    let c := fun u k => guardScaleCoeff q (guardWeight J) (coeff u k) (words u k)
    let pure := fun s i => (q:F)^guardWeight J i * guardPure (denom J) (point (ok s) (v s)) i
    let approx := fun s => (a s).approx True
    (∀ u k, (∑ i, k i) ≤ order → ∀ t ∈ support u k,
      IdealClears (Ideal.span {((b*q^(6*r):ℕ):𝓞 F)}) (c u k t)) ∧
    (∀ (τ : F →+* ℂ) u k t, ‖τ (c u k t)‖ ≤ ‖τ (coeff u k t)‖) ∧
    (∀ u s k, entry77Expand (support u k) (c u k) (words u k) (pure s) =
      entry77Expand (support u k) (coeff u k) (words u k) (guardPure (denom J) (point (ok s) (v s)))) ∧
    ∀ d u s, s ∉ except d u → ∀ i, localPair 1 ((((q:ℝ)^2)⁻¹)^(cut+1))
      (g d (pure s i)) (eval (pt d) (MvPolynomial.map (g d) (approx (shift d s) i))) := by
  refine guardWeighted q cut ok v a g pt shift except support coeff words hq hc hl ?_
  intro d u s hs
  obtain ⟨ho,hx,hb,hw,hw',hi,hy,hy'⟩ := h d u s hs
  refine ⟨ho,hx,hb,hw,hw',?_,hy,hy'⟩
  intro i j
  simpa only [pow_zero,one_mul] using (hi i j).pair
#print axioms guardWeightedActual19
end Q484.HeightGrid
