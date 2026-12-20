import Q484.Crystal.ExceptionFourAlgebraicWeights

namespace Q484.Crystal

/-- Stability may include semilinear symmetries of the readout. -/
theorem exceptionNeroPreimageDefined {K U V γ : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (T : U →ₗ[K] V) (B : Submodule K V) (W : Submodule K U)
    (A : γ → V → V) (lift : B ≤ LinearMap.range T)
    (pre : B.comap T ≤ W)
    (stable : ∀ g y, y ∈ W.map T → A g y ∈ W.map T)
    (defined : Submodule K V → Prop) (hdefined : defined (W.map T))
    (generate : ∀ S : Submodule K V, defined S → B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S) : W = ⊤ := by
  have contain : B ≤ W.map T := by
    intro y hy
    obtain ⟨x,rfl⟩ := lift hy
    exact ⟨x,pre hy,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z,hz,he⟩ := generate (W.map T) hdefined contain stable
    (show T x ∈ LinearMap.range T from ⟨x,rfl⟩)
  have hd : x - z ∈ B.comap T := by
    change T (x - z) ∈ B
    rw [map_sub,he,sub_self]
    exact B.zero_mem
  simpa only [sub_add_cancel] using W.add_mem (pre hd) hz

theorem exceptionNeroPreimage {K U V γ : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (T : U →ₗ[K] V) (B : Submodule K V) (W : Submodule K U)
    (A : γ → V → V) (lift : B ≤ LinearMap.range T)
    (pre : B.comap T ≤ W)
    (stable : ∀ g y, y ∈ W.map T → A g y ∈ W.map T)
    (generate : ∀ S : Submodule K V, B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S) : W = ⊤ := by
  exact exceptionNeroPreimageDefined T B W A lift pre stable (fun _ => True) trivial
    (fun S _ => generate S)

/-- The row data used for coefficient separation over the ground field. -/
def exceptionNeroReadoutRows {L K D V : Type} [Field L] [Field K] [Algebra L K]
    [AddCommGroup D] [Module L D] [AddCommGroup V] [Module L V] [Module K V]
    (ι : D →ₗ[L] V) (S : Submodule K V) : Prop :=
  ∃ (A : Type) (ρ : A → V →ₗ[K] K) (r : A → D →ₗ[L] L),
    (∀ u, u ∈ S ↔ ∀ a, ρ a u = 0) ∧
    ∀ a v, ρ a (ι v) = algebraMap L K (r a v)

variable {U V I γ : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [Fintype I]

/-- Choose the coefficients before any stopping row is specified. -/
theorem exceptionNeroPreimageWeights (E : Type) [Field E] [NumberField E]
    [Algebra E ℂ] (v : I → U) :
    ∃ c : I → ℂ, (∀ i, IsAlgebraic ℚ (c i)) ∧
      ∀ r : U →ₗ[ℂ] ℂ, (∀ i, ∃ a : E, r (v i) = algebraMap E ℂ a) →
        r (∑ i, c i • v i) = 0 → ∀ i, r (v i) = 0 := by
  obtain ⟨c,hc,ha⟩ := exceptionFourAlgebraicWeights E I
  refine ⟨c,ha,?_⟩
  intro r hr hz i
  choose a h using hr
  have eq : ∑ j, a j • c j = 0 := by
    rw [map_sum] at hz
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro j _
    rw [map_smul,h,smul_eq_mul,Algebra.smul_def,mul_comm]
  rw [h,Fintype.linearIndependent_iff.mp hc a eq i,map_zero]

/-- One vector works for every row-defined stable subspace, and its readout
is nonzero as witnessed by a single target row. -/
theorem exceptionNeroPreimageGeneratorDefined (E : Type) [Field E] [NumberField E]
    [Algebra E ℂ] (T : U →ₗ[ℂ] V) (B : Submodule ℂ V)
    (A : γ → V → V) (lift : B ≤ LinearMap.range T)
    (defined : Submodule ℂ V → Prop)
    (generate : ∀ S : Submodule ℂ V, defined S → B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S)
    (v : I → U) (span : Submodule.span ℂ (Set.range v) = B.comap T)
    (read : V →ₗ[ℂ] ℂ) (values : ∀ i, ∃ a : E, read (T (v i)) = algebraMap E ℂ a)
    (nz : ∃ i, read (T (v i)) ≠ 0) :
    ∃ c : I → ℂ, (∀ i, IsAlgebraic ℚ (c i)) ∧
      T (∑ i, c i • v i) ∈ B ∧ T (∑ i, c i • v i) ≠ 0 ∧
      ∀ W : Submodule ℂ U, defined (W.map T) → (∀ g y, y ∈ W.map T → A g y ∈ W.map T) →
        (∀ x, x ∉ W → ∃ r : U →ₗ[ℂ] ℂ, W ≤ LinearMap.ker r ∧
          (∀ i, ∃ a : E, r (v i) = algebraMap E ℂ a) ∧ r x ≠ 0) →
        (∑ i, c i • v i) ∈ W → W = ⊤ := by
  obtain ⟨c,ha,sep⟩ := exceptionNeroPreimageWeights E v
  refine ⟨c,ha,?_,?_,?_⟩
  · change (∑ i, c i • v i) ∈ B.comap T
    rw [← span]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · intro h
    obtain ⟨i,hi⟩ := nz
    apply hi
    exact sep (read.comp T) values (by rw [LinearMap.comp_apply,h,map_zero]) i
  intro W hdefined stable rows hw
  refine exceptionNeroPreimageDefined T B W A lift ?_ stable defined hdefined generate
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_contra hx
  obtain ⟨r,hr,hv,hn⟩ := rows (v i) hx
  exact hn (sep r hv (LinearMap.mem_ker.mp (hr hw)) i)

theorem exceptionNeroPreimageGenerator (E : Type) [Field E] [NumberField E]
    [Algebra E ℂ] (T : U →ₗ[ℂ] V) (B : Submodule ℂ V)
    (A : γ → V → V) (lift : B ≤ LinearMap.range T)
    (generate : ∀ S : Submodule ℂ V, B ≤ S →
      (∀ g y, y ∈ S → A g y ∈ S) → LinearMap.range T ≤ S)
    (v : I → U) (span : Submodule.span ℂ (Set.range v) = B.comap T)
    (read : V →ₗ[ℂ] ℂ) (values : ∀ i, ∃ a : E, read (T (v i)) = algebraMap E ℂ a)
    (nz : ∃ i, read (T (v i)) ≠ 0) :
    ∃ c : I → ℂ, (∀ i, IsAlgebraic ℚ (c i)) ∧
      T (∑ i, c i • v i) ∈ B ∧ T (∑ i, c i • v i) ≠ 0 ∧
      ∀ W : Submodule ℂ U, (∀ g y, y ∈ W.map T → A g y ∈ W.map T) →
        (∀ x, x ∉ W → ∃ r : U →ₗ[ℂ] ℂ, W ≤ LinearMap.ker r ∧
          (∀ i, ∃ a : E, r (v i) = algebraMap E ℂ a) ∧ r x ≠ 0) →
        (∑ i, c i • v i) ∈ W → W = ⊤ := by
  obtain ⟨c,ha,hb,hn,hc⟩ := exceptionNeroPreimageGeneratorDefined E T B A lift
    (fun _ => True) (fun S _ => generate S) v span read values nz
  exact ⟨c,ha,hb,hn,fun W => hc W trivial⟩

#print axioms exceptionNeroPreimageDefined
#print axioms exceptionNeroPreimageGeneratorDefined
#print axioms exceptionNeroPreimage
#print axioms exceptionNeroPreimageWeights
#print axioms exceptionNeroPreimageGenerator
end Q484.Crystal
