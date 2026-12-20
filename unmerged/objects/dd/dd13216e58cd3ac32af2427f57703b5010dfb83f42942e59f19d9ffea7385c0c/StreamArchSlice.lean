import Q484.SingleCrystal.DyadicStreamLetters
import Q484.HeightFull.ChosenSignedFixedWordMass
import Q484.HeightGrid.OrbitPolynomial
import Q484.Smooth.WordDen
import Q484.Tensor.HeightWhole
namespace Q484.SingleCrystal
open Q484.General Q484.HeightGrid Q484.Tensor Q484.Smooth Q484.Compression
open Q484.Spectral Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem streamArchSlice {F X V Z : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype V] {H rows N len bits U M T rank p d n : ℕ}
    (P : Z → Matrix X X (MvPolynomial V F)) (y : ℝ)
    (digits : Fin (rows*len) × Bool → ℤ → List Z)
    (shift : Fin (rows*len) × Bool → ℕ → ℤ)
    {weight : Fin (rows*len) × Bool → ℕ → F} {corr : Fin (rows*len) × Bool → Matrix X X F}
    {out : Matrix (sliceEndpoint H rows N len) X F}
    {input : Matrix X (sliceEndpoint H rows N len) F}
    {mass : ℝ} (hm : 0 ≤ mass)
    (hp : ∀ l i j, (P l i j).totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ,
      ∑ e ∈ (P l i j).support, ‖τ ((P l i j).coeff e)‖ ≤ mass)
    (hd : ∀ r j, j ∈ waveIndices y → (digits r (shift r j)).length ≤ p)
    (hh : WholeHeight bits U M T rank weight corr out input) (node : V → Fin n) (τ : F →ₐ[ℚ] ℂ) :
    let B := (1 + (Fintype.card X:ℝ)*(mass*(max (n:ℝ) 1)^d))^p
    let term := sliceMatrix (rawPoly P (fun r j => digits r (shift r j)) weight corr (waveIndices y))
      word (out.map C) (input.map C)
    ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
        τ (eval (fun a => ((node a).val : F)) (term ab.1 ab.2)))‖ + 1 ≤
      (Fintype.card X:ℝ)^(rows*len+1) * (2^M + 2 / (2:ℝ)^bits)^2 *
        (((waveIndices y).card:ℝ) * ((1 + 2 / (2:ℝ)^bits) * B) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))^(rows*len) + 1 := by
  intro B term
  let z := fun a => ((node a).val : F)
  let A := fun l => (P l).map (eval z)
  have hA (l : Z) (i j : X) : ‖τ.toRingHom (A l i j)‖ ≤ mass*(max (n:ℝ) 1)^d := by
    have hx (a : V) : ‖τ (z a)‖ ≤ (n:ℝ) := by
      simp only [z,map_natCast,Complex.norm_natCast]
      exact_mod_cast (node a).isLt.le
    refine (Q484.Signed.Direct.signed_eval_mass τ (P l i j) z (hp l i j).1 hx).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa [nodeMass] using (hp l i j).2 τ
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (r : Fin (rows*len) × Bool) (j : ℕ) (hj : j ∈ waveIndices y) (a b : X) :
      ‖τ.toRingHom (((digits r (shift r j)).map A).prod a b)‖ ≤ B := by
    simpa only [B,add_comm] using Q484.Smooth.wordSize A τ.toRingHom (by positivity)
      hA _ (hd r j hj) a b
  refine add_le_add_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) _
  intro ab
  have h := orbit_slice_eval (Z := A) (digits := digits) (x := y) z out input
    (fun r j => ((digits r (shift r j)).map P).prod) weight corr shift
    (fun r j _ => polynomial_word_eval P z _) ab.1 ab.2
  change ‖τ.toRingHom (term.map (eval z) ab.1 ab.2)‖ ≤ _
  rw [show term.map (eval z) ab.1 ab.2 = _ from h]
  simpa only [word_length] using sliceK_size
    ((fun r => ∑ j ∈ waveIndices y, weight r j • ((digits r (shift r j)).map A).prod) + corr)
    word out input τ.toRingHom (by positivity : 0 ≤ 2^M + 2 / (2:ℝ)^bits)
    (by positivity : 0 ≤ ((waveIndices y).card:ℝ) * ((1 + 2 / (2:ℝ)^bits) * B) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))
    (fun r => stationSize τ.toRingHom (waveIndices y) (weight r)
      (fun j => ((digits r (shift r j)).map A).prod) (corr r)
      (fun j _ => hh.1 r j τ.toRingHom) (hw r) (hh.2.1 r τ.toRingHom))
    (hh.2.2.1 τ.toRingHom) (hh.2.2.2 τ.toRingHom) (ab.1.1,ab.1.2,ab.2)
#print axioms streamArchSlice
end Q484.SingleCrystal
