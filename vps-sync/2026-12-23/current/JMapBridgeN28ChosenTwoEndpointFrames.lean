import N22ChosenDiskValues

namespace Q484.Crystal
open MvPowerSeries
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]


/- Q484Recovery162 条件支援。冻结卡引用的 N28.txt 未找到，按卡面绑定。
   R、K、σ、A 和 p、r、hq、hc 待由实际长模型、Frobenius 及其系数条件替换。
   hx、hu、hv 及三项完备性由模型的整环数据提供；f、hf、inj、hp、hπ
   由实际嵌入及范数归一化提供。P、h0、dP 待代入同一归一化水平解。
   b、v、s、hs、hs1、hb、hv1 与 δ、n、small 待由实际中心、方向和缩放给出。
   P₀ W₀ P₁ W₁ 的两个正序乘积回填 flexJetEndpoint 的 h₀、h₁。
   系数界及同两个乘积回填 Entry77Pure.transportSolution 第20–22行
   hP、inv、last，取 q=(p^r:ℕ) 的实数像。原件到位后实代并复验。 -/
theorem n28ChosenTwoEndpointFrames
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let q := p^r
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∀ P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 → (∀ i, P.map (pderiv i) = M i * P) →
      ∀ (b v : σ → K) (s : ℝ), 0 ≤ s → s < 1 →
        (∀ i, ‖b i‖ ≤ s) → (∀ i, ‖v i‖ ≤ 1) →
        ∀ (δ : K) (n : ℕ),
        let h := (2 : K)^n
        let u := δ / h
        ‖u‖ < 1 →
        let ρ := max s ‖u‖
        let t := b + u • v
        let W := P.adjugate
        let P₀ := P.map (traceTransportValue b)
        let W₀ := W.map (traceTransportValue b)
        let P₁ := P.map (traceTransportValue t)
        let W₁ := W.map (traceTransportValue t)
        0 ≤ ρ ∧ ρ < 1 ∧ (∀ i, ‖b i‖ ≤ ρ) ∧ (∀ i, ‖t i‖ ≤ ρ) ∧
        1 ≤ (q : ℝ) ∧
        (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q:ℝ)*d.degree)) ∧
        (∀ i j d, ‖coeff d (W i j)‖ ≤ max 1 ((q:ℝ)*d.degree)) ∧
        (∀ i j, HasSum (traceTransportTerm b (P i j)) (P₀ i j) ∧
          HasSum (traceTransportTerm b (W i j)) (W₀ i j) ∧
          HasSum (traceTransportTerm t (P i j)) (P₁ i j) ∧
          HasSum (traceTransportTerm t (W i j)) (W₁ i j)) ∧
        P₀ * W₀ = 1 ∧ W₀ * P₀ = 1 ∧ P₁ * W₁ = 1 ∧ W₁ * P₁ = 1 := by
  intro q M P h0 dP b v s hs hs1 hb hv1 δ n h u small ρ t W P₀ W₀ P₁ W₁
  have hr : 0 ≤ ρ := hs.trans (le_max_left _ _)
  have hr1 : ρ < 1 := max_lt hs1 small
  have center (i : σ) : ‖b i‖ ≤ ρ := (hb i).trans (le_max_left _ _)
  have endpoint (i : σ) : ‖t i‖ ≤ ρ := by
    change ‖b i + u * v i‖ ≤ max s ‖u‖
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hb i) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv1 i)
  have hq1 : 1 ≤ (q : ℝ) := by
    have hh : 1 ≤ q := hq.le
    exact_mod_cast hh
  obtain ⟨_,_,_,_,bounds,values⟩ :=
    n22ChosenDiskValues A hq hc hx hu hv f hf inj hp hπ P h0 dP
  have left := values ρ hr hr1 b center
  have right := values ρ hr hr1 t endpoint
  refine ⟨hr,hr1,center,endpoint,hq1,fun i j d => (bounds i j d).1,
    fun i j d => (bounds i j d).2,?_,left.2.1,left.2.2.1,right.2.1,right.2.2.1⟩
  intro i j
  exact ⟨(left.1 i j).1,(left.1 i j).2.1,(right.1 i j).1,(right.1 i j).2.1⟩

#print axioms n28ChosenTwoEndpointFrames
end Q484.Crystal
