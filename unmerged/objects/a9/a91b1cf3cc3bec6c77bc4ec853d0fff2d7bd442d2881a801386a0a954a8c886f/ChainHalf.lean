import Q484.SingleCrystal.ChainShiftInput
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure CurveHalf {F S I D J A : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [AddCommGroup A]
    (P : Type) [Fintype P] [DecidableEq P] [Nonempty P]
    (N g C c q : ℕ) (embed : (J → A) ↪ I) (recv : Finset (FinitePlace F))
    (m exponent : ℕ) (R : ℝ)
    (letters : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F) where
  [finiteLetters : Fintype S]
  loci : ∀ K : Finset P, J → Finset (↥K → A)
  hbad : ∀ K : Finset P, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))
  accept : ↥recv → I → Prop
  arch : InfinitePlace F → I → Prop
  good : (P → J → A) → FinitePlace F → I → Prop
  ha : ∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤ Fintype.card (J → A)
  hw : ∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤ Fintype.card (J → A)
  other : let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
              (fun K => incidenceSamples K (productLoci (loci K)))
          ∀ f ∉ incidence, Function.Injective f →
            (∀ (v : ↥recv) x, accept v x → good f v.val x) ∧
            (∀ l ∉ recv, ∀ x, (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ c)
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


end Q484.MovingCompare
