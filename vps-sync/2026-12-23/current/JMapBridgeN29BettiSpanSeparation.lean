import JMapBridgeN29SinglePeriodLower

namespace Q484.PackSeven
open Q484.Crystal Q484.Katz Q484.JointCrystal
open Module

/- N29pre 未编号前言末句。用 N26 对指定作用矩阵的实际迹、行列式及理想等式
替换 t、det、plain。用 N30betti 的同族 André 作用矩阵及基上等式消去 coeff、action。
在同一提升的 de Rham 基 D 和 Betti 基 B 上调用，整体缩放不改变分离结论。 -/
theorem n29BettiSpanSeparation (k : Type) {K V ι : Type}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
    (D B : Basis (Fin 2) K V) (u : ι → Module.End K V) (d : ι) (t det : k)
    (plain : entry75PlainStatement k (LinearMap.toMatrix D D (u d)) t det)
    (coeff : ι → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ a j, u a (B j) = ∑ i, algebraMap k K (coeff a i j) • B i) :
    let WD := Submodule.span k (Set.range D)
    let WB := Submodule.span k (Set.range B)
    (∃ j, u d (D j) ∉ WD) ∧
    (∀ a, ∀ v ∈ WB, u a v ∈ WB) ∧ WD ≠ WB ∧
    ∀ c : K, c ≠ 0 → WD ≠ Submodule.span k (Set.range (fun j => c • B j)) := by
  classical
  intro WD WB
  have coord (i : Fin 2) (v : V) (hv : v ∈ WD) :
      D.repr v i ∈ Set.range (algebraMap k K) := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      by_cases h : j = i
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [Finsupp.single_apply,h,Ne.symm h]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r,hr⟩ := hx
      obtain ⟨s,hs⟩ := hy
      exact ⟨r+s, by simp [hr,hs]⟩
    | smul r x _ hx =>
      obtain ⟨s,hs⟩ := hx
      refine ⟨r*s,?_⟩
      rw [map_mul,hs,← IsScalarTower.algebraMap_smul K r x,map_smul,
        Finsupp.smul_apply,smul_eq_mul]
  have bad : ∃ j, u d (D j) ∉ WD := by
    by_contra! h
    apply (n29SinglePeriodLower k (fun (_ : Unit) a => LinearMap.toMatrix D D (u a))
      () d t det plain).2
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact coord i _ (h j)
  have stable (b : Fin 2 → V)
      (hb : ∀ a j, u a (b j) = ∑ i, algebraMap k K (coeff a i j) • b i)
      (a : ι) (v : V) (hv : v ∈ Submodule.span k (Set.range b)) :
      u a v ∈ Submodule.span k (Set.range b) := by
    let W := Submodule.span k (Set.range b)
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [hb]
      refine W.sum_mem fun i _ => ?_
      rw [IsScalarTower.algebraMap_smul]
      exact W.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      change ((u a).restrictScalars k) (r • x) ∈ W
      rw [map_smul]
      exact W.smul_mem r hx
  have sep (W : Submodule k V) (h : ∀ a, ∀ v ∈ W, u a v ∈ W) : WD ≠ W := by
    intro e
    obtain ⟨j,hj⟩ := bad
    apply hj
    rw [e]
    apply h
    rw [← e]
    exact Submodule.subset_span ⟨j,rfl⟩
  refine ⟨bad,stable B action,sep WB (stable B action),?_⟩
  intro c _
  apply sep
  apply stable
  intro a j
  rw [map_smul,action,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm c _ _

#print axioms n29BettiSpanSeparation
end Q484.PackSeven
