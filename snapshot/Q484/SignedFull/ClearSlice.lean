import Q484.SignedFull.RightSlice
import Q484.HeightGrid.MarkProductIntegral

namespace Q484.HeightGrid
open Q484.Tensor MvPolynomial NumberField
noncomputable section
variable {F V X Y Z W I J : Type} [Field F] [NumberField F]

theorem clearsGrid.of_scalar {d : ℕ} {c : F}
    (h : ∃ z : 𝓞 F, (d : F) * c = algebraMap (𝓞 F) F z) :
    clearsGrid d (C c : MvPolynomial V F) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨C z, by rw [map_C, ← map_mul, hz]⟩

variable [Fintype X] [DecidableEq X]

theorem clearsGrid.matrix_mul {a b : ℕ}
    {A : Matrix Y X (MvPolynomial V F)} {B : Matrix X Z (MvPolynomial V F)}
    (hA : ∀ i j, clearsGrid a (A i j)) (hB : ∀ i j, clearsGrid b (B i j))
    (i : Y) (j : Z) : clearsGrid (a*b) ((A*B) i j) := by
  rw [Matrix.mul_apply]
  exact clearsGrid.sum _ _ _ (fun k _ => (hA i k).mul (hB k j))

theorem clearsGrid.word {d : ℕ} {ops : Z → Matrix X X (MvPolynomial V F)}
    (h : ∀ z i j, clearsGrid d (ops z i j)) (w : List Z) (i j : X) :
    clearsGrid (d^w.length) ((w.map ops).prod i j) := by
  induction w generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | cons z w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact clearsGrid.matrix_mul (h z) ih i j

def sliceDenom (dc dout dop din n : ℕ) := dc * (dout * (dop^n * din))

theorem clearsGrid.slice {dc dout dop din n : ℕ}
    {ops : Z → Matrix X X (MvPolynomial V F)} {words : W → List Z}
    {out : Matrix Y X F} {input : Matrix X Y F} {c : F}
    (hop : ∀ z i j, clearsGrid dop (ops z i j))
    (ho : ∀ i j, ∃ z : 𝓞 F, (dout : F) * out i j = algebraMap (𝓞 F) F z)
    (hi : ∀ i j, ∃ z : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, (dc : F) * c = algebraMap (𝓞 F) F z)
    (hl : ∀ w, (words w).length ≤ n) (l : W × Y) (k : Y) :
    clearsGrid (sliceDenom dc dout dop din n)
      (C c * sliceMatrix ops words (out.map C) (input.map C) l k) := by
  simp only [sliceMatrix, Matrix.of_apply, sliceDenom]
  refine (clearsGrid.of_scalar hc).mul (clearsGrid.matrix_mul ?_ ?_ _ _)
  · exact fun i j => clearsGrid.of_scalar (ho i j)
  · refine clearsGrid.matrix_mul ?_ ?_
    · exact fun i j => (clearsGrid.word hop _ i j).dvd (pow_dvd_pow _ (hl l.1))
    · exact fun i j => clearsGrid.of_scalar (hi i j)

theorem sliceDenom_dvd {dc dout dop din base ec eo ep ei : ℕ}
    (hc : dc ∣ base^ec) (ho : dout ∣ base^eo) (hp : dop ∣ base^ep)
    (hi : din ∣ base^ei) (n : ℕ) :
    sliceDenom dc dout dop din n ∣ base^(ec + (eo + (ep*n + ei))) := by
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact mul_dvd_mul hc (mul_dvd_mul ho (mul_dvd_mul (pow_dvd_pow_of_dvd hp n) hi))

variable [Nonempty (MarkParam I J)]

def MarkSeries.polyConstant (p : MvPolynomial (MarkParam I J) F) : MarkSeries I J F Unit where
  terms h := if h = 0 then {()} else ∅
  jet _ _ := p
  index _ _ _ := Classical.arbitrary (MarkParam I J)

theorem MarkSeries.polyConstant_integral (x : I → F)
    {p : MvPolynomial (MarkParam I J) F} {base N factor cut deg jet u v d : ℕ}
    (hp : clearsGrid d p) (hd : d ∣ base^u*N^v)
    (hu : u ≤ cut+deg+jet) (hv : v ≤ cut+deg+jet) :
    (MarkSeries.polyConstant p).integralTerms x base N factor cut deg jet := by
  intro h _ b hb
  have hh : h = 0 := by
    by_contra hn
    simp [MarkSeries.polyConstant, hn] at hb
  subst h
  refine ⟨[], 0, u, v, by simp, by simp, Nat.zero_le _, hu, hv, ?_⟩
  simpa [MarkSeries.term, MarkSeries.polyConstant] using hp.dvd hd

end
end Q484.HeightGrid
