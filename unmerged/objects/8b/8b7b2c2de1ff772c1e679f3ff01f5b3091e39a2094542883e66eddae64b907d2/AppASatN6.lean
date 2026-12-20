import Q484.Unnumbered.EqualSide

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics Real

structure SublatticeSideTest (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z H : ℤ) where
  e : Option κ ≃ Fin 3 × Fin 3
  he : e none = (0,0)
  N : ℕ
  hn : NeZero N
  S : AddSubgroup (Fin 3 × Fin 3 → ZMod N)
  hm : S.index = m
  h : Matrix (Fin 3) (Fin 3) ℂ
  hs : h.transpose = h
  enumS : Fintype S
  hc : letI : NeZero N := hn
       letI : Fintype S := enumS
       ∃ U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ,
         U * sampleJets (latticePair S) (latticeNode (fun i : Fin 3 × Fin 3 => h i.1 i.2)) m = 1
  g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N)
  M : Matrix (Fin 3) (Fin 3) (ZMod N)
  hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l)
  n : ℕ
  B : ℕ
  a : Fin (n+1) → Option κ → ℤ
  lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i))
  basis : ∀ i j, (a i j).natAbs ≤ B
  T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)
  hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T
  index : 1 < (S.map g.toAddMonoidHom ⊔ T).index
  /-- The price may use any recomputed reduction, independently of the saturated T. -/
  reduction : AddSubgroup (Fin 3 × Fin 3 → ZMod N)
  price : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ reduction).index
  s : Fin (n+1) → ℂ
  dist : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m

theorem SublatticeSideTest.full {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {z H : ℤ}
    (p : SublatticeSideTest κ m z H) (hH : 0 < H+1) (hm : H+1 ≤ m) :
    Nonempty (SepFull κ m z H ((m:ℝ)^1 / 2^m)) := by
  letI : NeZero p.N := p.hn
  letI : Fintype p.S := p.enumS
  obtain ⟨U,hU⟩ := p.hc
  have hc := sepConditioned_of_sampleJets p.S p.h U hU
  have ho := six_outside_span p.e p.he p.a p.S p.T p.hT p.h p.hs hc p.g p.M p.hg p.index
  exact sample_full p.e p.he m z H hH hm p.n p.B (sepSixDimension p.e p.a p.lin ho)
    (sepSixPrice p.S p.g p.reduction p.hm p.price) p.a p.lin ho p.basis p.s p.dist

theorem sublattice_side_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (D : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z → Nonempty (SublatticeSideTest κ (m t) z
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  classical
  obtain ⟨m,hm,hp',h⟩ := sepAllScaleFull hp
  refine ⟨m,hm,hp',?_⟩
  intro κ _ _ D grid passes _ hg he
  have hgeo : ∀ᶠ t in atTop, ∀ z ∈ grid t, z ≠ 0 → z ≠ 1 →
      z ≠ -((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊) →
      ∀ _ : Unit, passes t z → Nonempty (SepFull κ (m t) z
        ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1)
        ((m t : ℝ)^1 / 2^(m t))) := by
    filter_upwards [he,hm.eventually (eventually_ge_atTop 1)] with t ht ht1
    intro z hz _ _ _ _ hw
    obtain ⟨w⟩ := ht z hz hw
    apply w.full
    · rw [sub_add_cancel]; positivity
    rw [sub_add_cancel]
    have hl : 0 < log 2 := log_pos (by norm_num)
    have ht0 := log_nonneg ht1
    have hb : (2 : ℝ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ ≤ m t := by
      apply (Real.log_le_log_iff (by positivity) (by linarith : (0:ℝ) < m t)).mp
      rw [Real.log_pow]
      apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hl.le).trans
      rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
      linarith
    exact_mod_cast hb
  simpa using h κ Unit 1 D grid (fun t z _ => passes t z) hg hgeo

#print axioms sublattice_side_exceptional
end Q484.Tensor


