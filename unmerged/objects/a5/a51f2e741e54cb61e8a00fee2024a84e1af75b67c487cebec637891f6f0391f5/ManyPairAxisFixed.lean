import Q484.JointCrystal.ManyPairFixedMask
import Q484.JointCrystal.ManyPairAxisLift
namespace Q484.JointCrystal
open Q484.Scales Q484.SingleCrystal Filter
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 4300000
variable {S L K : Type} [Fintype S] [DecidableEq S] [Field L]
  [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

variable (h : Fin d ≃ Letter S)

open Q484.HeightFull Q484.Smooth
local notation "Vars" => (Unit × P Lab)
variable [NumberField L] [IsUltrametricDist K] [CompleteSpace K]
set_option backward.isDefEq.respectTransparency true
open scoped Classical in
theorem manyPairAxisFixed (φ : L →+* K) (A D : Option S → Polynomial L)
    (i : traceTransportBall K →+* K) (B : S → Matrix (Fin 2) (Fin 2) K)
    (t : L) (ℓ : ℕ) (ρ α : ℝ) (c : ℕ) (seq deg : ℕ → ℕ)
    (mask : PairMaskTarget h φ A D i B t ℓ ρ α c seq deg) :
    ∃ hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0,
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ t ∧
    (∀ s : PowerSeries (traceTransportBall K), HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ t)^n) (e s)) ∧
    ∀ W L₀ : ℝ, 0 ≤ W → (ℓ:ℝ) ≤ (2:ℝ)^W → 0 < L₀ → ‖φ t‖ / ρ ≤ (2:ℝ)^(-L₀) →
    ∀ᶠ n in atTop,
    let P₀ := precision α (seq n) (deg n)
    let R₀ := smoothR (seq n)
    let H := ⌈P₀ * R₀^((c:ℝ)+2)⌉₊
    ∀ {F V U : Type} [Field F] [Algebra L F] (σ : F →+* K),
    σ.comp (algebraMap L F) = φ →
    ∀ (lift : S × Fin 5 → V) (z : V → K)
    (_hz : ∀ j, fiveShears (fun l => z (lift (j,l))) = B j)

    {N : ℕ} (shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (valid valid₁ : (Fin d → ZMod N) → Prop)
    (a₀ a₁ : (Fin d → ZMod N) → Values (F:=F) Lab)
    (pair : ∀ x, (valid₁ (shift.symm x).toAdd ↔ valid x.toAdd) ∧
      (valid x.toAdd → manyPairAxisGeometry h φ A D hn i σ e (a₀ x.toAdd) (a₁ (shift.symm x).toAdd)))
    (J : ℕ) (q : U → MvPolynomial Vars L),
    let f := fun u => manyPairJetSource (q u)
    let cost := P₀ * R₀ ^ (c:ℝ)
    ∀ D₀ b₀ : ℕ, 0 < b₀ → (D₀:ℝ) ≤ cost → Real.log b₀ ≤ cost →
    (∀ u, (f u).totalDegree ≤ D₀) →
    (∀ u, MvPolynomial.C (b₀ : L) * f u ∈ jetIntegral _ (integralClosure ℤ L).toSubring) →
    ((J+1:ℕ):ℝ) ≤ cost →
    let q₀ := fun u => rename (manyPairJetRename S) (jetManyTransport Prod.fst A D (f u) t H)
    let poly := fun u (x : Multiplicative (Fin d → ZMod N)) => manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun j => (A j.1).eval 0))
      q₀ (point (valid x.toAdd) (a₀ x.toAdd)) u
    let raw := fun u (y : Multiplicative (Fin d → ZMod N)) => Q484.HeightFull.jetAtPoint (denom Lab)
      (fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h L l))
      q (point (valid₁ y.toAdd) (a₁ y.toAdd)) u
    ∀ m : ℝ, 0 ≤ m → ∀ u y k, (∑ j, k j) ≤ J → ‖σ (raw u y k)‖ ≤ (2:ℝ)^m →
      Q484.Tensor.localPair ((2:ℝ)^m) ((2:ℝ)^(-40*P₀)) (σ (raw u y k))
        (eval z (MvPolynomial.map σ (poly u (shift y) k))) := by
  obtain ⟨hn,e,ex,es,bound⟩ := mask
  refine ⟨hn,e,ex,es,?_⟩
  intro W L₀ hW hw hL hl
  filter_upwards [bound W L₀ hW hw hL hl] with n step
  intro P₀ R₀ H F V U _ _ σ hφ lift z hz N shift valid valid₁ a₀ a₁ pair J q f cost D₀ b₀ hb hd hlog hf hi hj q₀ poly raw m hm u y k hk hraw
  have hjk : (Finsupp.equivFunOnFinite.symm k).degree < J+1 := by
    rw [Q484.Katz.entry77JetIndexDegree]
    exact Nat.lt_succ_of_le hk
  have hpair := pair (shift y)
  rw [Equiv.symm_apply_apply] at hpair
  exact step σ hφ lift z hz (a₀ (shift y).toAdd) (a₁ y.toAdd) hpair.1 (J+1) q u k hjk
    (fun hy => hpair.2 (hpair.1.mp hy)) D₀ b₀ (hf u) hb (hi u) hd hj hlog m hm hraw
#print axioms manyPairAxisFixed
end
end Q484.JointCrystal
