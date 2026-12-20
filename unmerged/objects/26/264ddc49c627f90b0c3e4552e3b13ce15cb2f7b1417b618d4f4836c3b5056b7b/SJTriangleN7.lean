import Q484.Spectral.SJFullSiteN7
namespace Q484.Spectral

def sjTriangleN7 (T : ImageTarget) : Prop :=
  ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
    ∃ x y z : ℝ × ℝ, T.dist u a = cartesianLength x z ∧
      T.dist v a = cartesianLength y z ∧ T.dist u v = cartesianLength x y ∧
      T.dist w a ≤ cartesianLength ((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2) z

theorem sjSquareN7 (x y : ℝ × ℝ) :
    cartesianLength x y ^ 2 = (x.1-y.1)^2 + (x.2-y.2)^2 := by
  unfold cartesianLength
  rw [Real.sq_sqrt (by positivity)]
  <;> ring

theorem sjCatN7 (T : ImageTarget) (h : T ∈ n6CompleteTargets)
    (geo : sjTriangleN7 T) : T ∈ n6CatTargets := by
  obtain ⟨m,hc,hn,hd⟩ := h.2
  letI : MetricSpace T.Y := m
  refine ⟨h.1,m,hc,hn,hd,?_⟩
  intro u v t ht ht'
  obtain ⟨w,hw⟩ := geo u v t ht ht'
  refine ⟨w,fun a => ?_⟩
  obtain ⟨x,y,z,hx,hy,hxy,hwa⟩ := hw a
  rw [← hd,← hd,← hd,← hd,hx,hy,hxy]
  refine (pow_le_pow_left₀ (h.1.nonneg w a) hwa 2).trans ?_
  rw [sjSquareN7,sjSquareN7,sjSquareN7,sjSquareN7]
  dsimp
  exact le_of_eq (by ring)

theorem sjComparisonExtensionN7
    (source : ∀ T ∈ sjFiniteTargetsN7, ∀ [Fintype T.Y],
      ∃ U ∈ n6CompleteTargets, sjTriangleN7 U ∧ ∃ e : T.Y ↪ U.Y,
      ∀ (D : T.Y → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost T.Y e D V = T.cost T.Y id D V) :
    sjFullSiteN7 := by
  intro T ht ft
  obtain ⟨U,hu,geo,e,cost⟩ := source T ht
  exact ⟨U,sjCatN7 U hu geo,e,cost⟩

#print axioms sjComparisonExtensionN7
end Q484.Spectral
