import U25
import U26_Div
import U26_Except
import Q484.Unnumbered.AllScaleBounds
import Q484.Unnumbered.SampleSequence

namespace Q484.Tensor.U26
open Q484.Stopping Q484.Unnumbered Filter Asymptotics U25
open scoped Classical
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 4500000

def RectPass (b : ℂ) (d m : ℕ) (C : ℝ) : Prop :=
  ∀ [NeZero m] {N : ℕ} [NeZero N]
      (hm : m ∣ N) [Fintype (rectSubgroup hm (height m))], N ≤ m^d →
      let H := height m
      let S := rectSubgroup hm H
      let L := rectLattice H
      let A := sampleJets (latticePair S) (latticeNode (fun a : Idx => node b a.1 a.2)) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧
        ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) ∧
        ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) ∧
        1 ≤ H ∧ 0 < scale m ∧
        (∀ x, x ∈ S ↔ ZMod.castHom hm (ZMod m) (x (1,1) - (H : ZMod N) * x (1,2)) = 0) ∧
        S.index = m ∧ L.map (rectReduce N) = rectSpace H N ∧
        (S ⊔ L.map (rectReduce N)).index = m ∧
        (∀ x, x ∈ L ↔ ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
        (∀ x : Idx → ℤ, ∀ a : ℤ, a ≠ 0 → a • x ∈ L → x ∈ L) ∧
        (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
        scale m ^ ((1 : ℝ) / 4 + 2 * (1 / (100 * 9 * 2)) * 2 * 5) *
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤ ((S ⊔ L.map (rectReduce N)).index : ℝ) ∧
        ∀ z : ℂ, (sample m z).transpose = sample m z ∧
          sample m z 1 1 = (H : ℂ) * sample m z 1 2 ∧
          (fun k : Idx => sample m z k.1 k.2) ∈
            Submodule.span ℂ (Set.range fun j k => (rectFive H j k : ℂ))

def NoEqual (κ : Type) [Fintype κ] [DecidableEq κ] (b : ℂ) (m : ℕ) (z : ℤ) : Prop :=
  let H := height m
  ∀ {N n B : ℕ} [NeZero N]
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
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m), False

private theorem heightRange {m : ℕ} (hm : 2 ≤ (m : ℝ)) :
    0 < height m + 1 ∧ height m + 1 ≤ (m : ℤ) := by
  unfold height
  rw [sub_add_cancel]
  refine ⟨by positivity, ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := Real.log_nonneg (show 1 ≤ (m : ℝ) by linarith)
  have hp : 0 < (m : ℝ) := by linarith
  suffices (2 : ℝ)^exponent m ≤ m by
    unfold exponent at this
    exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow]
  unfold exponent
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hl.le).trans
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
  linarith

private theorem gcdCover (m : ℕ) (z : ℤ) (hz : z ≠ 0)
    (hle : |(z : ℝ)| / (Int.gcd z (height m+1) : ℝ) ≤ (m : ℝ) ^ (9/10 : ℝ)) :
    exceptional m z := by
  let a := Int.gcd z (height m+1)
  have hd : (a : ℤ) ∣ z := Int.gcd_dvd_left _ _
  have hp : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    rw [h,Nat.cast_zero,zero_dvd_iff] at hd
    exact hz hd)
  have ha : (a : ℤ) ∣ (2 : ℤ)^exponent m := by
    have h : (a : ℤ) ∣ height m+1 := Int.gcd_dvd_right _ _
    simpa only [height,sub_add_cancel,exponent] using h
  obtain ⟨v,hv⟩ := hd
  refine Or.inr (Or.inr (Or.inr ⟨a,hp,ha,v,hv,?_⟩))
  change |(z : ℝ)| / (a : ℝ) ≤ _ at hle
  have hp' : 0 < (a : ℝ) := by exact_mod_cast hp
  rw [hv,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp',
    mul_comm, mul_div_cancel_right₀ _ hp'.ne'] at hle
  have hb : v.natAbs ≤ cutoff m := Nat.le_floor (by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact hle)
  simpa using Int.ofNat_le.mpr hb

theorem separation {p : ℕ} (hp : p.Prime) (b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ))) ∧
        ∀ᶠ t in atTop, RectPass b d (m t) C ∧
          ∀ z ∈ grid t, ¬ exceptional (m t) z → NoEqual κ b (m t) z := by
  obtain ⟨q,m,hm,hq,cost⟩ := sample_sequence hp
  obtain ⟨C,hC,rect⟩ := rectangular b hb d
  have hn : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp hm
  refine ⟨m,C,hC,hn,fun t => (hq t).1,?_⟩
  intro κ _ _ D grid hg
  refine ⟨negligible hm grid,?_⟩
  filter_upwards [hn.eventually rect, hg, u26_div_scale hm,
    hm.eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop ((Fintype.card κ : ℝ)+1)),
    hm.eventually (eventually_ge_atTop (Nat.factorial 9 : ℝ)),
    cost (D+2+(D+2)+2),cost (1+3)] with t hr hgrid scaleB h2 hc hf h1 h4
  refine ⟨hr,?_⟩
  intro z hz out
  have nz : z ≠ 0 := fun h => out (.inl h)
  have no : z ≠ 1 := fun h => out (.inr (.inl h))
  have ns : z ≠ -height (m t)-1 := by
    intro h
    apply out
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [h]
    unfold height exponent
    ring
  obtain ⟨hpos,hle⟩ := heightRange h2
  obtain ⟨hcst,hu⟩ := sepFullBounds (z := z) D 1 (q t) (Fintype.card κ)
    h2 hc hf (hgrid z hz) h1.1 h4.2
  unfold NoEqual
  intro H N n B _ e he a lin S T _ hT U hU g M hgm hi hB hidx ha s h
  apply out
  apply gcdCover _ _ nz
  exact u26_div b e he a lin S T hT U hU g M hgm hi hB hidx z H hpos hle ha s h
    (q t) (hq t).2 hcst (by simpa only [Int.cast_abs,H,height] using hu)
    nz no ns scaleB.1 scaleB.2

#print axioms separation
end Q484.Tensor.U26
