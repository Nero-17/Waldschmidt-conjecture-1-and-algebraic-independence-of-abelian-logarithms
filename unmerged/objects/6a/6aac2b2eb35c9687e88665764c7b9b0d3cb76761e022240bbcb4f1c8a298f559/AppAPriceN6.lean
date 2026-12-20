import Q484.Unnumbered.EqualSide

namespace Q484.Tensor
open Q484.Stopping Filter Asymptotics Real

/-- The fixed exponent 1/9 is the only instance of the uniform small-basis
condition needed on this nine-dimensional family. The scale is local to each test. -/
structure FWSideTest (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) (z H : ℤ) where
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
  scale : ℝ
  large : 1 < scale
  index : scale ≤ (S.map g.toAddMonoidHom ⊔ T).index
  small : (B : ℝ) ≤ scale ^ ((1:ℝ)/9)
  s : Fin (n+1) → ℂ
  dist : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^(m^4)

theorem FWSideTest.equalSide {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z H : ℤ} (p : FWSideTest κ m z H) :
    Nonempty (EqualSideTest κ m z H) := by
  obtain ⟨u,_⟩ := integralForm_column_basis p.a p.lin
  have hd := Fintype.card_le_of_injective (fun i => p.e (u i)) (p.e.injective.comp u.injective)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
  have hs := p.large
  have hpos : 0 < p.scale := lt_trans zero_lt_one hs
  have hb : (p.B : ℝ)^(p.n+1) ≤ p.scale := by
    calc
      _ ≤ (p.scale ^ ((1:ℝ)/9))^(p.n+1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) p.small _
      _ ≤ (p.scale ^ ((1:ℝ)/9))^9 :=
        pow_le_pow_right₀ (Real.one_le_rpow hs.le (by norm_num)) (by omega)
      _ = p.scale := by
        rw [← Real.rpow_mul_natCast hpos.le]
        norm_num
  refine ⟨⟨p.e,p.he,p.N,p.hn,p.S,p.hm,p.h,p.hs,p.enumS,p.hc,p.g,p.M,p.hg,
    p.n,p.B,p.a,p.lin,p.basis,p.T,p.hT,?_,?_,p.s,?_⟩⟩
  · exact_mod_cast hs.trans_le p.index
  · exact_mod_cast hb.trans p.index
  · intro i
    refine (p.dist i).trans (one_div_le_one_div_of_le (by positivity) ?_)
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_self_pow (by decide) m

theorem fw_side_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (D : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z → Nonempty (FWSideTest κ (m t) z
          ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1))) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hp',h⟩ := equal_side_exceptional hp
  refine ⟨m,hm,hp',?_⟩
  intro κ _ _ D grid passes _ hg he
  apply h κ D grid passes hg
  filter_upwards [he] with t ht
  intro z hz hpass
  obtain ⟨w⟩ := ht z hz hpass
  exact w.equalSide

#print axioms FWSideTest.equalSide
#print axioms fw_side_exceptional
end Q484.Tensor
