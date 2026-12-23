import U27SublatticeDistance
import U27ActualSublatticeRatio
import U27_Large

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Q484.Unnumbered Module
open scoped Classical
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

private theorem u27SubReindex {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (e : Option κ ≃ Idx) (W : Submodule ℚ (Idx → ℚ))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin n) ℤ T) :
    LinearIndependent ℂ (fun j => integralForm ℂ (fun i => (t j).val.val (e i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have zero (k : Idx) : ∑ i, c i * ((t i).val.val k : ℂ) = 0 := by
    simpa [LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using
      LinearMap.congr_fun hc (Pi.single (e.symm k) 1)
  apply Fintype.linearIndependent_iff.mp (appASubBasisN6 W T t) c
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,integralForm_apply,
    smul_eq_mul,Finset.mul_sum,← mul_assoc,LinearMap.zero_apply]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,zero]

theorem u27_actual_both_indices {κ : Type} [Fintype κ] [DecidableEq κ]
    {N n m B : ℕ} [NeZero N] (b : ℂ) (z : ℤ)
    (no : U27Large.NoLarge κ b m z)
    (e : Option κ ≃ Idx) (he : e none = (0,0))
    (W : Submodule ℚ (Idx → ℚ)) (v : Basis (Fin (n+1)) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) (t : Basis (Fin (n+1)) ℤ T)
    (hB : 0 < B) (hb : ∀ j, ‖(t j).val.val‖ ≤ (B : ℝ))
    (S : AddSubgroup (Idx → ZMod N)) [Fintype S] (hm : S.index = m)
    (U : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Idx => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (Idx → ZMod N) ≃+ (Idx → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hd : let H := U25.height m
      Metric.infDist (WithLp.toLp 2 (fun i : Idx => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) :
          EuclideanSpace ℂ Idx) (complexSpace W : Set _) ≤ 1 / 2^m)
    (r : ℝ) (hr : 3^9 < r) :
    let J := (lattice W).toAddSubgroup.map (reduceIntegral N)
    let G := AddSubgroup.closure (Set.range fun j => reduceIntegral N (t j).val.val)
    let D := (S.map g.toAddMonoidHom ⊔ J).index
    let D' := (S.map g.toAddMonoidHom ⊔ G).index
    D' ≤ m ∧ (1 < D → D' < B^(n+1)) ∧
      (D = 1 → D' ≤ T.index ∧ (D' : ℝ) / (B : ℝ)^(n+1) ≤ 3^9) ∧
      (D' : ℝ) < r * (B : ℝ)^(n+1) := by
  intro J G D D'
  let a := fun j i => (t j).val.val (e i)
  let H := U25.height m
  let x := fun i : Idx => (sepZ (2*Real.pi*Complex.I) z -
    (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2
  have closureEq : AddSubgroup.closure
      (Set.range fun j i => (a j (e.symm i) : ZMod N)) = G := by
    have col : (fun j i => (a j (e.symm i) : ZMod N)) =
        (fun j => reduceIntegral N (t j).val.val) := by
      funext j i
      change ((t j).val.val (e (e.symm i)) : ZMod N) = ((t j).val.val i : ZMod N)
      rw [Equiv.apply_symm_apply]
    rw [col]
  have big (h : 1 < D) : D' < B^(n+1) := by
    apply lt_of_not_ge
    intro price
    have hprice : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ AddSubgroup.closure
        (Set.range fun j i => (a j (e.symm i) : ZMod N))).index := by
      rw [closureEq]
      exact price
    have bound (j : Fin (n+1)) (i : Option κ) : (a j i).natAbs ≤ B := by
      apply (Nat.cast_le (α := ℝ)).mp
      simpa only [a,Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs] using
        (norm_le_pi_norm (t j).val.val (e i)).trans (hb j)
    obtain ⟨_,_,_,s,_,hs⟩ := u27_sublattice_distance W v T t e x (ε := 1 / 2^m) hd
    have join : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ J :=
      appALatticeJoinN6 (N := N) e W (fun j => (t j).val)
    exact no e he a (u27SubReindex e W T t) S J join U hU g M hg h hprice hm bound s hs
  have pos : 0 < (B : ℝ) := by exact_mod_cast hB
  have small (h : D = 1) : D' ≤ T.index ∧ (D' : ℝ) / (B : ℝ)^(n+1) ≤ 3^9 := by
    obtain ⟨_,index,_,_,ratio⟩ := u27_actual_sublattice_ratio W v T t
      (S.map g.toAddMonoidHom) h (B : ℝ) pos hb
    exact ⟨index,ratio⟩
  refine ⟨U27Large.recomputed_le S g G hm,big,small,?_⟩
  have powpos := pow_pos pos (n+1)
  by_cases h : D = 1
  · exact (div_lt_iff₀ powpos).mp ((small h).2.trans_lt hr)
  · have nz : D ≠ 0 := (S.map g.toAddMonoidHom ⊔ J).index_ne_zero_of_finite
    have strict : (D' : ℝ) < (B : ℝ)^(n+1) := by exact_mod_cast big (by omega)
    exact strict.trans_le (le_mul_of_one_le_left powpos.le
      ((by norm_num : (1 : ℝ) ≤ 3^9).trans hr.le))

#print axioms u27_actual_both_indices
end Q484.Tensor
