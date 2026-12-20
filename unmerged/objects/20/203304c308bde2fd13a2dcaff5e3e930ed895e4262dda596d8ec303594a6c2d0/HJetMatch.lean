import Q484.HeightGrid.HJet
namespace Q484.HeightGrid
open PowerSeries
variable {K L : Type} [NormedField K] [NormedField L]
    {x y b : ℕ → K} {g : K} {X Y B : ℕ → L}

theorem HJet.uniq {x' y' b' : ℕ → K}
    (a : HJet x y b g) (a' : HJet x' y' b' g)
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) (hb : b 0 = b' 0) (n : ℕ) :
    x n = x' n ∧ y n = y' n ∧ b n = b' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨hx,hy,hb⟩
    | succ n =>
      obtain ⟨u,v,w⟩ := ih n (by omega)
      rw [a.dx,a'.dx,a.db,a'.db,a.dy,a'.dy,u,v]
      have e : (∑ i ∈ Finset.range (n+1), (n.choose i : K) * (x i * x (n-i))) =
          ∑ i ∈ Finset.range (n+1), (n.choose i : K) * (x' i * x' (n-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(ih i (Finset.mem_range.mp hi)).1,(ih (n-i) (by omega)).1]
      rw [e]
      exact ⟨rfl,rfl,rfl⟩

theorem HJet.transport (a : HJet x y b g) (f : K →+* L) :
    HJet (f ∘ x) (f ∘ y) (f ∘ b) (f g) := by
  refine ⟨fun n => congrArg f (a.dx n),?_,fun n => congrArg f (a.db n)⟩
  intro n
  simp only [Function.comp_apply,a.dy,map_sub,map_mul,map_ofNat,map_sum,map_natCast,
    apply_ite f,map_div₀,map_zero]

theorem HJet.kernel_map (a : HJet x y b g) (f : K →+* L)
    (a' : HJet X Y B (f g))
    (hx : f (x 0) = X 0) (hy : f (y 0) = Y 0) (hb : f (b 0) = B 0) :
    PowerSeries.map f (hJetKernel x (b 0)) = hJetKernel X (B 0) := by
  ext n
  rw [coeff_map,hJetKernel,hJetKernel,coeff_mk,coeff_mk]
  change f _ = _
  match n with
  | 0 => exact map_zero f
  | 1 => exact (map_neg f _).trans (congrArg Neg.neg hb)
  | m+2 =>
    have hm : f (x m) = X m := ((a.transport f).uniq a' hx hy hb m).1
    simp only [map_neg,map_div₀,map_natCast,hm]
#print axioms HJet.kernel_map
end Q484.HeightGrid
