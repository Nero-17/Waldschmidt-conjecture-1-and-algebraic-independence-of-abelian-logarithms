import U26_Char
import U26_Approx
import Q484.Unnumbered.AllScaleBounds
import Q484.Unnumbered.SixDimension

namespace Q484.Tensor
open Q484.Stopping Q484.Unnumbered Filter Real

/-- Bounds on the very same coprime sequence as the approximation lemma. -/
theorem u26_minor_sequence {p : ℕ} (hp : p.Prime) :
    ∃ (q : ℕ → ℚ) (m : ℕ → ℕ), Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
    (∀ n, (m n).Coprime p ∧ |4*π^2 - q n| < 1 / ((q n).den : ℝ)^2) ∧
    ∀ D d : ℕ, ∀ᶠ n in atTop, ∀ z : ℤ, |(z : ℝ)| ≤ (m n : ℝ)^D →
      let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m n) / log 2)⌋₊ - 1
      ((d : ℝ)+1) * ((Nat.factorial 9 : ℝ)*m n) * ((m n : ℝ)^1/2^(m n)) <
        1/(2*((q n).den : ℝ)) ∧
      2 * (↑|(1-z)*(H+1+z)| : ℝ) * ((Nat.factorial 9 : ℝ)*m n) < (q n).den := by
  obtain ⟨q,m,hd,ht,hq,_⟩ := u26_approx hp
  have hr : Tendsto (fun n => ((q n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  refine ⟨q,m,ht,fun n => ⟨(hq n).1,(hq n).2.1⟩,?_⟩
  intro D d
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop ((d : ℝ)+1)),
    ht.eventually (eventually_ge_atTop (Nat.factorial 9 : ℝ)),
    hr.eventually (sep_log_upper (D+2+(D+2)+2)), ht.eventually (sep_log_lower (1+3)),
    hr.eventually (eventually_ge_atTop 1)] with n ha hb hc hu hl h1
  intro z hz
  have h := hl _ h1 (hq n).2.2.1
  rw [Real.rpow_natCast] at h
  have hd0 : 0 < ((q n).den : ℝ) := by linarith
  have h2 : (m n : ℝ)^(1+3) / 2^(m n) < 1 / (2*((q n).den : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact h
  obtain ⟨hcst,haq⟩ := sepFullBounds (z := z) D 1 (q n) d ha hb hc hz
    (hu _ (by linarith) (hq n).2.2.2) h2
  exact ⟨hcst, by simpa only [Int.cast_abs] using haq⟩

private theorem u26_coeff {κ : Type} [Fintype κ] [DecidableEq κ] {m δ : ℝ} {z H : ℤ}
    (p : SepFull κ m z H δ) (q : ℚ)
    (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2) (hδ : 0 ≤ δ)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * m) * δ < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * m : ℝ) < q.den)
    :
    let A := (1-z)*(H+1+z)
    let B := z*(z-1)
    sepInSpan p.a (A • (Pi.single none 1 : Option κ → ℤ)) ∧
    sepInSpan p.a (B • p.X 0 + A • p.X 1) ∧
    sepInSpan p.a (B • (H • p.X 2 + p.X 3) + A • p.X 4) := by
  let R := (p.n+1+1)*(p.n+1).factorial*p.B^(p.n+1)
  have hr : (R : ℝ) ≤ Nat.factorial 9 * m := by
    have h := p.dim
    have hfac : ((p.n+1+1).factorial : ℝ) ≤ Nat.factorial 9 := by
      exact_mod_cast Nat.factorial_le (show p.n+1+1 ≤ 9 by omega)
    unfold R
    rw [← Nat.factorial_succ,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul hfac p.price (by positivity) (by positivity)
  have hcost' : Fintype.card (Option κ) * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) hδ) hcost
  have hu' : 2 * (|(1-z)*(H+1+z)| * (R : ℤ)) < (q.den : ℤ) := by
    rw [← mul_assoc]
    exact_mod_cast (mul_le_mul_of_nonneg_left hr
      (show (0 : ℝ) ≤ 2 * (↑|(1-z)*(H+1+z)| : ℝ) by positivity)).trans_lt hu
  let A := (1-z)*(H+1+z)
  let B := z*(z-1)
  let U := A • (Pi.single none 1 : Option κ → ℤ)
  let V := B • p.X 0 + A • p.X 1
  let W := B • (H • p.X 2 + p.X 3) + A • p.X 4
  have mem (Y : Option κ → ℤ) (hy : Y = U ∨ Y = V ∨ Y = W) : sepInSpan p.a Y := by
    apply sepIntegralSpan
    by_contra hn
    have hi : LinearIndependent ℂ (fun i => integralForm ℂ
        (Fin.cons (α := fun _ => Option κ → ℤ) Y p.a i)) := by
      convert p.lin.finCons hn using 1
      funext i
      cases i using Fin.cases <;> rfl
    obtain ⟨F,hF,hz,hb⟩ := sep_minor_form p.a Y hi p.B p.basis
    have hsize (i : Option κ) : |F (Pi.single i 1)| ≤ (R:ℤ) :=
      hb _ (by intro j; simp only [Pi.single_apply]; split <;> norm_num)
    have he : 2 * |F U| < (q.den : ℤ) := by
      unfold U
      rw [map_smul,smul_eq_mul,abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsize none) (abs_nonneg A)) (by norm_num)) hu'
    obtain ⟨h₀,h₁,h₂⟩ := sepDistance p.a U V W q hq R δ hδ hcost' p.s p.dist F hz hsize he
    apply hF
    rcases hy with h|h|h
    · rw [h]; exact h₀
    · rw [h]; exact h₁
    · rw [h]; exact h₂
  exact ⟨mem U (.inl rfl),mem V (.inr (.inl rfl)),mem W (.inr (.inr rfl))⟩

theorem u26_minor {κ : Type} [Fintype κ] [DecidableEq κ]
    {N m n B : ℕ} [NeZero N] (b : ℂ)
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin (n+1) → Option κ → ℤ)
    (lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)) [Fintype S]
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Fin 3 × Fin 3 => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index)
    (hb : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T).index) (hidx : S.index = m)
    (z H : ℤ) (hH : 0 < H+1) (hm : H+1 ≤ m)
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m)
    (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * (m:ℝ)) *
      ((m:ℝ)^1 / 2^m) < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * (m:ℝ)) < q.den) :
    let A := (1-z)*(H+1+z)
    let C := z*(z-1)
    (S.map g.toAddMonoidHom ⊔ u26Sym N).index = 1 ∧ n+1 ≤ 8 ∧
    sepInSpan a (A • (Pi.single none 1 : Option κ → ℤ)) ∧
    sepInSpan a (C • sampleFive e 0 + A • sampleFive e 1) ∧
    sepInSpan a (C • (H • sampleFive e 2 + sampleFive e 3) + A • sampleFive e 4) := by
  have hchar := (u26_char S b U hU g M hg).2
  let Z := sepZ (2*Real.pi*Complex.I) b
  have hs : Z.transpose = Z := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  have ho := six_outside_span e he a S T hT Z hs (sepConditioned_of_sampleJets S Z U hU) g M hg hi
  have hd := sepSixDimension e a lin ho
  have price := sepSixPrice S g T hidx hb
  have dist : ∀ i, ‖((((1-z)*(H+1+z)) • (Pi.single none 1 : Option κ → ℤ)) i : ℂ) *
    (2*Real.pi*Complex.I)^2 +
    (((z*(z-1)) • sampleFive e 0 + ((1-z)*(H+1+z)) • sampleFive e 1) i : ℂ)*(2*Real.pi*Complex.I) +
    (((z*(z-1)) • (H • sampleFive e 2 + sampleFive e 3) + ((1-z)*(H+1+z)) • sampleFive e 4) i : ℂ) -
    ∑ j, ((1+(H:ℂ))*s j) * (a j i : ℂ)‖ ≤ (m:ℝ)^1 / 2^m := by
    have hpos : 0 < (H:ℝ)+1 := by exact_mod_cast hH
    have hp : (1:ℂ)+H ≠ 0 := by
      rw [add_comm]
      exact_mod_cast hH.ne'
    intro i
    have hx : (Pi.single none 1 : Option κ → ℤ) i = symmetricEntry 0 0 (e i).1 (e i).2 := by
      have hiff : i = none ↔ (e i).1 = 0 ∧ (e i).2 = 0 := by
        rw [← e.injective.eq_iff,he,Prod.ext_iff]
      simp [Pi.single_apply,symmetricEntry,hiff]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx, sampleFive, ← mul_assoc]
    have hu := sample_expansion (2*Real.pi*Complex.I) z H hp (e i).1 (e i).2
    simp only [← mul_assoc] at hu
    rw [← hu]
    have hs : (∑ j, (1+(H:ℂ)) * s j * (a j i : ℂ)) = (1+(H:ℂ)) * ∑ j, s j * (a j i : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [hs, ← mul_sub, norm_mul]
    have hn : ‖(1:ℂ)+H‖ ≤ (m:ℝ) := by
      rw [add_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact_mod_cast hm
    refine (mul_le_mul hn (h i) (norm_nonneg _) (Nat.cast_nonneg m)).trans_eq ?_
    rw [← mul_div_assoc, mul_one, pow_one]
  let P : SepFull κ m z H ((m:ℝ)^1 / 2^m) :=
    ⟨n,B,hd,price,a,sampleFive e,lin,ho,ha,fun t i => symmetricFive_bound t _ _,
      fun j => (1+(H:ℂ))*s j,dist⟩
  exact ⟨hchar,by omega,u26_coeff P q hq (by positivity) hcost hu⟩

#print axioms u26_minor_sequence
#print axioms u26_minor
end Q484.Tensor
