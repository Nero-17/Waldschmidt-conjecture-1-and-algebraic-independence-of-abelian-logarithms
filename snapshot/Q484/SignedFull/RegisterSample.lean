import Q484.HeightGrid.OrbitSampled
namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare
open Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
private theorem complex_register (i : Matrix ((Core × A) × Rep) X ℂ)
    (p : Matrix X ((Core × A) × Rep) ℂ) (hp : p * i = 1)
    (τ : F →+* ℂ) (a : W → F) 
    (out : Matrix (sliceEndpoint H m N s) X ℂ) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (M : Fin (m*s) × Bool → J → Matrix X X ℂ)
    (block : Fin (m*s) × Bool → J → A → Matrix Core Core ℂ)
    (rankCost fee : Fin (m*s) × Bool → J → ℕ) (err : Fin (m*s) × Bool → J → ℝ) (S : Finset J)
    (h : ∀ t j, j ∈ S → ∃ L E : Matrix X X ℂ,
      ((op t j).map (eval a)).map τ = M t j + L + E ∧
      L.rank ≤ rankCost t j ∧ ∀ x y, ‖E x y‖ ≤ err t j)
    (hr : ∀ t j, j ∈ S → (i * M t j * p -
      repeatedBlock Rep (Matrix.blockDiagonal (block t j))).rank ≤ fee t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * err t j) ≤ δ)
    (ha : ∀ t x y, ‖(((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
      (c t).map C).map (eval a)).map τ x y‖ + δ ≤ R)
    (ho : ∀ x y, ‖out x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map τ x y‖ ≤ R)
    (u v coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hpBound : ∀ x y, ‖p x y‖ ≤ u) (hiBound : ∀ x y, ‖i x y‖ ≤ v)
    (cost : Fin (m*s) × Bool → J → ℝ)
    (hblock : ∀ t j, j ∈ S → ∀ b x y, ‖block t j b x y‖ ≤ cost t j)
    (hcore : ∀ t, (∑ j ∈ S, ‖τ (w t j)‖ * cost t j) ≤ coreBound)
    (hwidth : ∀ t, (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j) ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * v * R * u + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * u) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) + (c t).map C
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      (sliceMatrix (fun t => ((poly t).map (eval a)).map τ) word out (input.map τ)) := by
  intro poly
  let P := inclusion (assignedEquiv Core A Rep).toEmbedding
  let U := p * P.transpose
  let V := P * i
  let ops := fun t => (((∑ j ∈ S, (C (w t j) : MvPolynomial W F) • op t j) +
    (c t).map C).map (eval a)).map τ
  let blocks := fun t b => ∑ j ∈ S, τ (w t j) • block t j ((Fintype.equivFin A).symm b)
  let ε := fun t => ∑ j ∈ S, ‖τ (w t j)‖ * err t j
  let r := fun t => (∑ j ∈ S, fee t j) + (((c t).map τ).rank + ∑ j ∈ S, rankCost t j)
  obtain ⟨B,E,D,hB,_,hmatrix⟩ := matrix_chain_family ops out (input.map τ) U V blocks ε r
    (padded_retraction _ p i hp) (fun t =>
      (polynomial_letter i p hp τ a (op t) (w t) (c t) (M t) (block t)
        (rankCost t) (fee t) (err t) S (h t) (hr t)).2)
  obtain ⟨hU,hV⟩ := assigned_bounds i p hiBound hpBound
  have hc' (t k x y) : ‖blocks t k x y‖ ≤ coreBound :=
    (assigned_weighted_bound τ w block S cost hblock t k x y).trans (hcore t)
  have hd' := extended_change_bounds U V ops B E blocks D ε r hB hu hv hR hc hU hV
    (fun t x y => (add_le_add le_rfl (he t)).trans (ha t x y)) hc' hwidth hbudget
  obtain ⟨hblocks,hl,hr'⟩ := endpoint_ranges U V out (input.map τ)
    (chainEnd H m N s) blocks hu hR hc hU hV ho hi hc' hleft hright hcap hentry hdigits
  have hh (t x y) : entryApprox R δ (ops t x y) (B t x y) := by
    have eq : ops t x y - B t x y = E t x y := by
      rw [(hB t).1,Matrix.add_apply,add_sub_cancel_left]
    have hb : B t x y = ops t x y - E t x y := by rw [← eq]; abel
    have he' := ((hB t).2.1 x y).trans (he t)
    refine ⟨(le_add_of_nonneg_right hd).trans (ha t x y), ?_, ?_⟩
    · rw [hb]
      exact (norm_sub_le _ _).trans ((add_le_add le_rfl he').trans (ha t x y))
    · rw [eq]; exact he'
  refine ⟨fun j b k => (extendLetter blocks j b k)ᵀ, fun j b => (extendLetter D j b)ᵀ,
    (out * U)ᵀ.submatrix id (chainEnd H m N s),
    (V * input.map τ)ᵀ.submatrix (chainEnd H m N s) id,
    sliceMatrix B word out (input.map τ),
    hblocks, fun j b => (hd' j b).1, fun j b => (hd' j b).2, hr', hl,
    fun x y => ?_, hmatrix⟩
  apply le_trans _ htol
  simpa only [slice, sliceMatrix, Matrix.of_apply, Matrix.mul_assoc, word_length, ops, poly] using
    slice_error ops B word out (input.map τ) R δ hh ho hi hd (x.1,x.2,y)


section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s H N : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ W : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

private theorem orbit_block_bound (V : Ξ → Matrix X X ℂ)
    (w : List Ξ) {b : ℝ} (h : ∀ a ∈ w, ∀ i j, ‖V a i j‖ ≤ b) (i j : X) :
    ‖(w.map V).prod i j‖ ≤ ((Fintype.card X : ℝ) * b)^w.length := by
  induction w generalizing i j with
  | nil => by_cases he : i = j <;> simp [he]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    exact (productEntry_norm_le (h a (by simp))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) i j).trans (by apply le_of_eq; ring)

private theorem signed_orbit_model (v : OrbitLetters τ g x Z digits)
    (node : W → K) 
    (out : Matrix (sliceEndpoint H m N s) X ℂ) (input : Matrix X (sliceEndpoint H m N s) K)
    (op : Fin (m*s) × Bool → ℕ → Matrix X X (MvPolynomial W K))
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hop : ∀ t j, j ∈ waveIndices x →
      (op t j).map (eval node) = ((digits t (u t j)).map Z).prod)
    (fee rank digits₀ : ℕ)
    (hrank : ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial W K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    (ho : ∀ i j, ‖out i j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (sliceMatrix (fun t => ((poly t).map (eval node)).map (orbitEmbedding τ g)) word out (input.map (orbitEmbedding τ g))) := by
  refine complex_register v.i v.p v.hip (orbitEmbedding τ g).toRingHom node out input op w c
    (fun t j => ((digits t (u t j)).map v.core).prod)
    (fun t j b => ((digits t (u t j)).map fun l => v.M l b).prod)
    (fun _ _ => fee) (fun _ _ => fee)
    (fun t j => (Fintype.card X : ℝ)^(digits t (u t j)).length *
      ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)
    (waveIndices x) ?_ ?_ R δ hd he ha ho hi v.V v.U coreBound cap entryBound budget digits₀
    (rank + (waveIndices x).card * (fee + fee)) hV hU hR hb v.hV v.hU
    (fun t j => ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length)
    ?_ hcore ?_ hbudget hleft hright hcap hentry hdigits tolerance htol
  · intro t j hj
    have h := v.split t (u t j) (hu t j hj)
    obtain ⟨model,hr,hm⟩ := orbitWordSelection (orbitEmbedding τ g).toRingHom Z
      v.core v.error v.ε (digits t (u t j)) v.digitSize v.digitError v.hDigit v.hError
      (fun l hl => (h l hl).1) (fun l hl i k => ((h l hl).2 i k).1)
      (fun l hl i k => ((h l hl).2 i k).2.1) (fun l hl i k => ((h l hl).2 i k).2.2)
    rw [hop t j hj]
    refine ⟨-(((digits t (u t j)).map v.core).prod - model),
      ((digits t (u t j)).map Z).prod.map (orbitEmbedding τ g).toRingHom - model, by abel, ?_, ?_⟩
    · have hn (Y : Matrix X X ℂ) : (-Y).rank ≤ Y.rank := by
        simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix X X ℂ) Y
      exact (hn _).trans (hr.trans (hrank t (u t j)).1)
    · intro i k
      rw [Matrix.sub_apply, norm_sub_rev]
      exact hm i k
  · intro t j hj
    refine le_trans ?_ (hrank t (u t j)).2
    simpa using orbit_word_rank v.i v.p v.hip
      (fun l : {l // l ∈ digits t (u t j)} => v.core l.val)
      (fun l => v.M l.val) (fun l => v.cost l.val)
      (fun l => v.grid t (u t j) (hu t j hj) l.val l.property) (digits t (u t j)).attach
  · intro t j hj b
    exact orbit_block_bound (fun l => v.M l b) (digits t (u t j))
      (fun l hl => v.hM t (u t j) (hu t j hj) l hl b)
  · intro t
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_add]
    have ht : ((c t).map (orbitEmbedding τ g).toRingHom).rank ≤ rank := hc t
    omega


open Q484.Height Q484.Crystal Q484.Readout
variable {D : Type}
theorem signed_sample_register {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (base : Ξ → D → Matrix X X K) (coef : Ξ → D → MvPolynomial (MarkParam I J) K)
    (S : Finset D) (scale : K)
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    :
    let node := fun j => gridNode K (i j)
    let op := sampledOps (weightedLetters base coef S) digits u
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial (MarkParam I J) K) • op t j) + (c t).map C
    let P := fun l k b => C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    ∀ (v : OrbitLetters τ g x (sampledLetters base coef S node) digits)
    (fee rank digits₀ : ℕ)
    (hrank : ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial (MarkParam I J) K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    (ho : ∀ l j, ‖wordEndpoint row col r a U n hn Ω hτ i (fun b => orbitEmbedding τ g scale • (out b).map (orbitEmbedding τ g)) y l j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance),
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (Matrix.of fun l k => ∑ b, orbitEmbedding τ g (eval node (P l k b)) *
        tensorAction (2*r) (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) n hn Ω U hτ)⁻¹) y b) := by
  intro node op poly P v fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tolerance
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol
  have hmodel := signed_orbit_model v node
    (wordEndpoint row col r a U n hn Ω hτ i (fun b => orbitEmbedding τ g scale • (out b).map (orbitEmbedding τ g)) y)
    input op w c u hu
    (orbit_word_eval (digits := digits) node (weightedLetters base coef S)
      (weightedLetters_eval base coef S node) u)
    fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tolerance
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol


  convert hmodel using 1
  ext l k : 1
  exact (sampled_exact_endpoint row col r a U n hn Ω hτ i y (orbitEmbedding τ g) scale poly out input l k).symm
end
end Q484.Signed
