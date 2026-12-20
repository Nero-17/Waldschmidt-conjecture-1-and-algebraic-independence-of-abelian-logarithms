import Q484.SingleCrystal.ChainShiftInput
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure ChainShiftJetGeometry {F I V : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I]
    (c : ℕ) (R A₀ B₀ H₀ : ℝ) (x : I → V → F) where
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
            (∀ l ∉ recv, ∀ x, (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ c)
  row : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, x y i = z) H₀
  archBound : ∀ v y, arch v y → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A₀
  finBound : let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
                  (fun K => incidenceSamples K (productLoci (loci K)))
             ∀ f ∉ incidence, Function.Injective f →
           ∃ b : FinitePlace F → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ s, coefficientCost s b (fun _ => 0) ≤ B₀) ∧
           ∀ v y, good f v y → ∀ i, v (x y i) ≤ Real.exp (b v)
end Q484.MovingCompare
