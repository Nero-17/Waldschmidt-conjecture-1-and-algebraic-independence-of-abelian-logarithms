import Q484.SingleCrystal.ChainShiftInput
import Q484.SingleCrystal.ChainVariableRows
import Q484.SingleCrystal.ChainFiniteRows
import Q484.Local.ReceivingPredicate

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.JointCrystal
open Q484.Geometry Q484.Smooth Q484.Readout Q484.Local Q484.Arch Q484.AddChange
open Q484.MovingCompare Q484.Division Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem curveVariableInput {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {M : Type} [Fintype M] [Nonempty M] (Q : M → fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {W I : Type} [Fintype W] [AddCommGroup I] [Fintype I] [DecidableEq I] {l : ℕ} (S : Finset (Fin l → ℕ))
    (mark : W → M) (src : M → I → FullGrid (Fin n) N)
    (den : M → FullGrid (Fin n) N → Ideal (𝓞 L))
    (A : M → FullGrid (Fin n) N → InfinitePlace L → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ u x, den u x ≠ ⊥)
    (hf : ∀ u x, normalizedLogNorm (den u x) ≤ Hf)
    (ha : ∀ u x v, 0 ≤ A u x v) (hc : ∀ u x, coefficientCost ∅ (fun _ => 0) (A u x) ≤ Ha)
    (hh : ∀ u x (v : InfinitePlace L), rowHeight C (Q u) label x v.embedding ≤ 2 * Real.exp (A u x v))
    (δ : W → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀) :
    let Y := ↥S × Multiplicative I
    let idx : Y ≃ I × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    ∀ (letters : W → Matrix Y Y L),
    (∀ w, ∃ coeff, letters w = shiftedJet S idx 1 coeff) →
    (∀ w y z, IdealClears (letterIdeal (den (mark w) (src (mark w) (idx y).1)) bits D a b₀ J) (letters w y z)) →
    (∀ w (ψ : L →+* ℂ) y z, ‖ψ (letters w y z)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
          (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C (Q (mark w)) label (src (mark w) (idx y).1) ψ * 2 ^ n)^D /
          rowGridRadius C (Q (mark w)) label (src (mark w) (idx y).1) ψ r M₁ m₀ ^ J)) →
    ∀ {P A₀ T : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype T] [DecidableEq T]
      [AddCommGroup A₀] [Fintype A₀] [DecidableEq A₀]
      (fw : complexBallApproximation L) (R : ℝ) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
      (g cap : ℕ) (hg : 0 < g) (hA : Fintype.card A₀ = N^(2*g)) (embed : (T → A₀) ↪ I)
      (loci : ∀ M : Finset P, T → Finset (↥M → A₀))
      (hbad : ∀ M : Finset P, M.card = g+1 → ∀ j,
        (loci M j).card ≤ cap*N^(2*(g+(g+1)*(g-1))))
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N) (c q : ℕ),
    let recv := receivingPlaces L place
    0 < q → c ≤ Fintype.card P → Fintype.card T*g ≤ c →
    3*((Fintype.card P).choose (g+1)*(Fintype.card T*cap)) < N^2 →
    3*(Fintype.card P * Fintype.card P) < Fintype.card (T → A₀) →
    3*(((recv.card+Fintype.card (InfinitePlace L))*Fintype.card I)*(Fintype.card P).choose c) < q^c →
    ∀ (accept : ↥recv → I → Prop) (arch : InfinitePlace L → I → Prop)
      (good : (P → T → A₀) → FinitePlace L → I → Prop),
    (∀ v x, (univ.filter fun a : T → A₀ => ¬accept v (x+embed a)).card*q ≤ Fintype.card (T → A₀)) →
    (∀ v x, (univ.filter fun a : T → A₀ => ¬arch v (x+embed a)).card*q ≤ Fintype.card (T → A₀)) →
    let incidence := (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun M => incidenceSamples M (productLoci (loci M)))
    (∀ f ∉ incidence, Function.Injective f →
        (∀ v : ↥recv, ∀ i, accept v i → good f v.val i) ∧
        (∀ v ∉ recv, ∀ x, (univ.filter fun i => ¬good f v (x+embed (f i))).card ≤ c)) →
    (∀ u x, maximalRow C (Q u) label x (den u x)) →
    ∀ (e : ℕ) (X : ℝ), (e:ℝ)*Real.log p ≤ Hf → 0 ≤ X → X ≤ Ha →
    (∀ v i, arch v i → ∀ u, rowHeight C (Q u) label (src u i) v.embedding ≤ 2*Real.exp X) →
    (∀ f ∉ incidence, Function.Injective f →
      (∀ (v : ↥recv) i, good f v.val i → ∀ u (h : chartKeep C (Q u) label (src u i)) j t,
        ‖algebraMap L (receiveField L p place ((receivingIndex L place).symm v))
          (sectionValue C.U (C.coord t) (gridBlock (Q u) label (src u i) j).toMul.left (h j))‖ ≤ (p:ℝ)^e) ∧
      ∃ w : FinitePlace L → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ s, coefficientCost s w (fun _ => 0) ≤ Hf - Real.log N) ∧
        ∀ v ∉ recv, ∀ i, good f v i → ∀ u (h : chartKeep C (Q u) label (src u i)) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (Q u) label (src u i) j).toMul.left (h j)) ≤ Real.exp (w v)) →
    let k := Fintype.card (Unit ⊕ (Option (Fin n) × ρ))
    let H := letterCost bits D a b₀ J n k m₀ B δ₀ r M₁ Hf Ha
    let aMax := (letterArchCost D J bits n k m₀ B δ₀ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    ∀ (B₀ m exponent : ℕ), 0 ≤ H → ballThreshold L + Fintype.card P * (Fintype.card M * H) ≤ B₀ * Real.log 2 →
    aMax ≤ m*R^(exponent+72) → (B₀:ℝ) ≤ m*R^(exponent+72) → Fintype.card M * (2*H/Real.log 2) ≤ m*R^(exponent+72) →
    Nonempty (CurveShiftInput m exponent c R letters) := by
  intro Y idx letters hjet clear bound P A₀ T _ _ _ _ _ _ _ _ fw R hsz g cap hg hA embed loci hbad
  intro p _ place _ _ hn c q recv hq hc₀ hcg hi hp ht accept arch good hacc hw incidence other hden
  intro e X he hX hAX hheight hgood k H aMax B₀ m exponent hh₀ hb₀ h₁ h₂ h₃
  obtain ⟨row,block,archdata⟩ := curveVariableRows C Q label S mark src den A bits D a b₀ J m₀
    hb hr hr' hM hB hI hf ha hc hh δ hδ letters hjet clear bound
  obtain ⟨hpos,harch⟩ := archdata X hX
  refine ⟨{ J := T, A := A₀, P := P, fw := fw, hsz := hsz, N := N, g := g, C := cap,
            hN := NeZero.pos N, hg := hg, hA := hA, embed := embed, loci := loci, hbad := hbad,
            recv := recv, q := q, hq := hq, hc := hc₀, hcg := hcg, hi := hi, hp := hp, ht := ht,
            accept := accept, arch := arch, good := good, ha := hacc, hw := hw, other := other,
            B := B₀, H := Fintype.card M * H, hh := mul_nonneg (Nat.cast_nonneg _) hh₀, hb := hb₀, row := row, block := block,
            aa := fun _ => aMax, aMax := aMax, Hbudget := Fintype.card M * (2*H/Real.log 2),
            haa := fun _ => hpos, hmax := fun _ => le_rfl,
            harch := fun v u i h => harch v u i (hheight v i h), hfin := ?_,
            hpos := hpos, h₁ := h₁, h₂ := h₂, h₃ := h₃ }⟩
  intro _ f hfi hinj
  obtain ⟨hrecv,w,hw₀,hw₁,hz⟩ := hgood f hfi hinj
  let restrict := fun a : M => fun u : {u : W // mark u = a} => letters u.val
  have indiv (j : M) := curveFiniteRows C (Q j) label p place hn (restrict j) (good f) (src j) (den j) (hden j)
    (bits := bits) (d := D) (a := a) (J := J) hb
    (fun u i x y => by
      have hc := clear u.val (x,Multiplicative.ofAdd i) (y,Multiplicative.ofAdd i)
      rw [u.property] at hc
      exact hc)
    w _ hw₀ hw₁ m₀ B δ₀ r M₁ Hf Ha X hB hr hr' hM (by linarith only) he hX hAX
    (fun v i h => hrecv v i h j) (fun v hv i h => hz v hv i h j)
  choose rate pos cost val using indiv
  refine ⟨fun v => ∑ j, rate j v, fun v => sum_nonneg (fun j _ => pos j v),?_,?_⟩
  · intro s
    let A₁ := ∑ v : InfinitePlace L, (v.mult : ℝ) / Module.finrank ℚ L * aMax
    have hA₁ : 0 ≤ A₁ := sum_nonneg (fun _ _ => mul_nonneg (by positivity) hpos)
    have hcard : (1:ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos (α:=M)
    have hsum := sum_le_sum (s := (univ : Finset M)) (fun j _ => cost j s)
    change (∑ v ∈ s, (∑ j, rate j v) / Module.finrank ℚ L) + A₁ ≤ _
    simp_rw [Finset.sum_div]
    rw [sum_comm]
    refine le_trans (b := (∑ j, ((∑ v ∈ s, rate j v / Module.finrank ℚ L) + A₁))) ?_ ?_
    · rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_left hA₁ hcard)
    · rw [sum_const,card_univ,nsmul_eq_mul] at hsum
      exact hsum
  · rintro v (_|u) i hi j t
    · change v ((1 : Matrix Y Y L) _ _) ≤ _
      rw [Matrix.one_apply]
      have h1 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
        (sum_nonneg (s := (univ : Finset M)) (fun j _ => pos j v))
      split
      · rw [map_one]; exact h1
      · rw [map_zero]; exact zero_le_one.trans h1
    · exact (val (mark u) v (some ⟨u,rfl⟩) i hi j t).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (single_le_sum (f := fun a => rate a v) (fun a _ => pos a v) (mem_univ (mark u))))

#print axioms curveVariableInput
end Q484.JointCrystal
