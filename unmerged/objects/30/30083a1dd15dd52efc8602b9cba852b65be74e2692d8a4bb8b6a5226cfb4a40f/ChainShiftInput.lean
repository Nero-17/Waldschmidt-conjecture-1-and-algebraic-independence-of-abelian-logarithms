import Q484.SingleCrystal.ChainSampleShift
import Q484.SingleCrystal.ChainWords
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure CurveShiftInput {F S I D : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (m exponent c : ℕ) (R : ℝ)
    (letters : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F) where
  [finiteLetters : Fintype S]
  J : Type
  A : Type
  P : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  [ga : AddCommGroup A]
  [fa : Fintype A]
  [da : DecidableEq A]
  [fp : Fintype P]
  [np : Nonempty P]
  [dp : DecidableEq P]
  fw : complexBallApproximation F
  hsz : Fintype.card P = ⌈R^31⌉₊^2
  N : ℕ
  g : ℕ
  C : ℕ
  hN : 0 < N
  hg : 0 < g
  hA : Fintype.card A = N ^ (2*g)
  embed : (J → A) ↪ I
  loci : ∀ K : Finset P, J → Finset (↥K → A)
  hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))
  recv : Finset (FinitePlace F)
  q : ℕ
  hq : 0 < q
  hc : c ≤ Fintype.card P
  hcg : Fintype.card J * g ≤ c
  hi : 3 * ((Fintype.card P).choose (g+1) * (Fintype.card J * C)) < N^2
  hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card (J → A)
  ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
      (Fintype.card P).choose c) < q^c
  accept : ↥recv → I → Prop
  arch : InfinitePlace F → I → Prop
  good : (P → J → A) → FinitePlace F → I → Prop
  ha : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤ Fintype.card (J → A)
  hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤ Fintype.card (J → A)
  other : let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
              (fun K => incidenceSamples K (productLoci (loci K)))
          ∀ f ∉ incidence, Function.Injective f →
            (∀ (v : ↥recv) x, accept v x → good f v.val x) ∧
            (∀ l ∉ recv, ∀ x, (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g)
  B : ℕ
  H : ℝ
  hh : 0 ≤ H
  hb : ballThreshold F + Fintype.card P * H ≤ B * Real.log 2
  row : ∀ i, jointEnvelope (K := F)
    (fun z => ∃ (u : Option S) (k r : D), Option.elim u 1 letters (k,Multiplicative.ofAdd i) (r,Multiplicative.ofAdd i) = z) H
  block : ∀ (u : Option S) (i j : D × Multiplicative I), i.2 ≠ j.2 → Option.elim u 1 letters i j = 0
  aa : InfinitePlace F → ℝ
  aMax : ℝ
  Hbudget : ℝ
  haa : ∀ l, 0 ≤ aa l
  hmax : ∀ l, aa l ≤ aMax
  harch : ∀ (l : InfinitePlace F) (u : Option S) i, arch l i → ∀ k r,
    ‖l.embedding (Option.elim u 1 letters (k,Multiplicative.ofAdd i) (r,Multiplicative.ofAdd i))‖ ≤ (2:ℝ)^aa l
  hfin : let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
            (fun K => incidenceSamples K (productLoci (loci K)))
         ∀ f ∉ incidence, Function.Injective f →
           ∃ b : FinitePlace F → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
           ∀ (l : FinitePlace F) (u : Option S) i, good f l i → ∀ k r,
             l (Option.elim u 1 letters (k,Multiplicative.ofAdd i) (r,Multiplicative.ofAdd i)) ≤ (2:ℝ)^b l
  hpos : 0 ≤ aMax
  h₁ : aMax ≤ m*R^(exponent+72)
  h₂ : (B:ℝ) ≤ m*R^(exponent+72)
  h₃ : Hbudget ≤ m*R^(exponent+72)

theorem CurveShiftInput.install {F S I D : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {m exponent c : ℕ} {R : ℝ}
    {letters : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F}
    (h : CurveShiftInput m exponent c R letters)
    (hm : 1 ≤ m) (he : 29 ≤ exponent) (hr : 4 ≤ R) (hc : (c:ℝ) ≤ R) :
    let Y := D × Multiplicative I
    ∃ shift : Matrix Y Y F,
      ((1-shift).rank:ℝ)*R^31 ≤ Fintype.card Y * (2*(c:ℝ)) ∧
      let shifted := fun t : Option S => Option.elim t 1 letters * shift
      jointEnvelope (fun z => ∃ t i j, shifted t i j = z)
        ((m:ℝ)*R^(exponent+101)*Real.log 2) ∧
      ∀ (ψ : F →+* ℂ) t i j, ‖ψ (shifted t i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(exponent+101)) := by
  letI := h.finiteLetters
  letI := h.fj
  letI := h.dj
  letI := h.ga
  letI := h.fa
  letI := h.da
  letI := h.fp
  letI := h.np
  letI := h.dp
  have hr₁ : 1 ≤ R := by linarith
  have hT : (Fintype.card h.P : ℝ) ≤ 4*R^62 := by
    rw [h.hsz,Nat.cast_pow,show 62 = 31*2 by decide,pow_mul]
    have hceil : (⌈R^31⌉₊:ℝ) ≤ 2*R^31 := by linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity),one_le_pow₀ hr₁ (n := 31)]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2).trans (by rw [mul_pow]; norm_num)
  let idx : D × Multiplicative I ≃ I × D := (Equiv.prodComm _ _).trans
    (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
  exact curveSampleShift (D := D) h.fw R hr₁ h.hsz h.hN h.hg h.hA h.embed h.loci h.hbad
    h.recv c h.q h.hq h.hc h.hcg h.hi h.hp h.ht h.accept h.arch h.good h.ha h.hw
    (fun f hf hfi => (h.other f hf hfi).1) (fun f hf hfi => (h.other f hf hfi).2) h.B h.H h.hh h.hb
    idx letters h.row (fun u i j hne => h.block u (idx.symm i) (idx.symm j) (fun heq => hne (congrArg Multiplicative.toAdd heq)))
    h.aa h.aMax h.Hbudget h.haa h.hmax h.harch h.hfin m exponent hm he hr hT hc h.hpos h.h₁ h.h₂ h.h₃
end Q484.MovingCompare
