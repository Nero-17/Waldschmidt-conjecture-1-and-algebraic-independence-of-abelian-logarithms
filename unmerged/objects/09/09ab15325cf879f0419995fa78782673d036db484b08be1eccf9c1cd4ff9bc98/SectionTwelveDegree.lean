import Q484.Curve.StollLinearDegree

namespace Q484.Curve
variable {k Y I : Type} [Field k]

/-- A finite section in any codimension lies in a proper hyperplane section.
The curve may be degenerate in the ambient projective space. -/
theorem sectionTwelveDegreeHyperplane (v : Y → I → k) (Z : Set Y) (inf : Z.Infinite)
    (U : Submodule k (I → k)) (fin : (Z ∩ v ⁻¹' (U : Set (I → k))).Finite) :
    ∃ l : (I → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) ∧ U ≤ LinearMap.ker l := by
  obtain ⟨z,hz,notin⟩ : ∃ z ∈ Z, v z ∉ U := by
    by_contra! h
    exact inf (fin.subset fun y hy => ⟨hy,h y hy⟩)
  have nz : U.mkQ (v z) ≠ 0 := by
    intro he
    apply notin
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at he
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k nz
  refine ⟨f.comp U.mkQ,⟨z,hz,hf⟩,?_⟩
  intro x hx
  have zero : U.mkQ x = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,zero,map_zero]

/-- Image degree in §12.2. The two geometric inputs are hyperplane Bézout
(counting local lengths on the image curve) and Bertini (a transverse cut
avoiding its singular points). No multiplicity on the source curve is used. -/
theorem sectionTwelveDegree (v : Y → I → k) (Z : Set Y) (inf : Z.Infinite) (d : ℕ)
    (lengths : ((I → k) →ₗ[k] k) → Y →₀ ℕ)
    (bezout : ∀ l : (I → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) →
      (∀ y, lengths l y ≠ 0 ↔ y ∈ Z ∧ l (v y) = 0) ∧
      ∑ y ∈ (lengths l).support, lengths l y = d)
    (bertini : ∃ l : (I → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) ∧ ∀ y, lengths l y ≤ 1) :
    stollLinearDegree v Z = d := by
  classical
  let sizes := {n : ℕ | ∃ U : Submodule k (I → k), (Z ∩ v ⁻¹' (U : Set (I → k))).Finite ∧
    (Z ∩ v ⁻¹' (U : Set (I → k))).ncard = n}
  have upper : ∀ n ∈ sizes, n ≤ d := by
    rintro _ ⟨U,fin,rfl⟩
    obtain ⟨l,proper,sub⟩ := sectionTwelveDegreeHyperplane v Z inf U fin
    obtain ⟨support,total⟩ := bezout l proper
    have inc : Z ∩ v ⁻¹' (U : Set (I → k)) ⊆ ↑(lengths l).support := by
      rintro y ⟨hy,hy'⟩
      exact Finsupp.mem_support_iff.mpr ((support y).mpr ⟨hy,LinearMap.mem_ker.mp (sub hy')⟩)
    calc
      _ ≤ (↑(lengths l).support : Set Y).ncard := Set.ncard_le_ncard inc (Finset.finite_toSet _)
      _ = (lengths l).support.card := by simp
      _ = ∑ _y ∈ (lengths l).support, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ (lengths l).support, lengths l y := Finset.sum_le_sum fun _ hy =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
      _ = d := total
  obtain ⟨l,proper,simple⟩ := bertini
  obtain ⟨support,total⟩ := bezout l proper
  have cut : Z ∩ v ⁻¹' (LinearMap.ker l : Set (I → k)) = ↑(lengths l).support := by
    ext y
    exact (support y).symm.trans Finsupp.mem_support_iff.symm
  have attained : d ∈ sizes := by
    refine ⟨LinearMap.ker l,?_,?_⟩
    · rw [cut]
      exact Finset.finite_toSet _
    rw [cut,← total]
    calc
      _ = ∑ _y ∈ (lengths l).support, (1 : ℕ) := by simp
      _ = _ := Finset.sum_congr rfl fun y hy => le_antisymm
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)) (simple y)
  exact le_antisymm (csSup_le' upper) (le_csSup ⟨d,fun _ h => upper _ h⟩ attained)

theorem sectionTwelveDegreeFinite (v : Y → I → k) (Z : Set Y) (fin : Z.Finite) :
    stollLinearDegree v Z = Z.ncard := by
  let sizes := {n : ℕ | ∃ U : Submodule k (I → k), (Z ∩ v ⁻¹' (U : Set (I → k))).Finite ∧
    (Z ∩ v ⁻¹' (U : Set (I → k))).ncard = n}
  have upper : ∀ n ∈ sizes, n ≤ Z.ncard := by
    rintro _ ⟨U,_,rfl⟩
    exact Set.ncard_le_ncard Set.inter_subset_left fin
  have full : Z ∩ v ⁻¹' ((⊤ : Submodule k (I → k)) : Set (I → k)) = Z := by simp
  have attained : Z.ncard ∈ sizes := ⟨⊤,by rw [full]; exact fin,congrArg Set.ncard full⟩
  exact le_antisymm (csSup_le' upper) (le_csSup ⟨Z.ncard,fun _ h => upper _ h⟩ attained)

theorem sectionTwelveDegreePoint (v : Y → I → k) (z : Y) :
    stollLinearDegree v {z} = 1 := by
  rw [sectionTwelveDegreeFinite v _ (Set.finite_singleton z)]
  simp

theorem sectionTwelveDegreeIrreducible [TopologicalSpace Y] [T1Space Y]
    (v : Y → I → k) (Z : Set Y) (irr : IsIrreducible Z) (d : ℕ)
    (point : ∀ z, Z = {z} → d = 1)
    (curve : Z.Infinite → ∃ lengths : ((I → k) →ₗ[k] k) → Y →₀ ℕ,
      (∀ l : (I → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) →
        (∀ y, lengths l y ≠ 0 ↔ y ∈ Z ∧ l (v y) = 0) ∧
        ∑ y ∈ (lengths l).support, lengths l y = d) ∧
      ∃ l : (I → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) ∧ ∀ y, lengths l y ≤ 1) :
    stollLinearDegree v Z = d := by
  by_cases fin : Z.Finite
  · obtain ⟨z,hz⟩ := irr.nonempty
    have eq : Z = {z} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz)
      intro x hx
      by_contra ne
      have cover : Z ⊆ {z} ∪ (Z \ {z}) := by
        intro y hy
        by_cases h : y = z
        · exact Or.inl h
        · exact Or.inr ⟨hy,h⟩
      obtain ⟨y,_,hy,hy'⟩ := isPreconnected_closed_iff.mp irr.isConnected.isPreconnected
        {z} (Z \ {z}) isClosed_singleton (fin.sdiff.isClosed) cover
        ⟨z,hz,rfl⟩ ⟨x,hx,hx,ne⟩
      exact hy'.2 hy
    rw [point z eq,eq,sectionTwelveDegreePoint]
  obtain ⟨lengths,bezout,bertini⟩ := curve fin
  exact sectionTwelveDegree v Z fin d lengths bezout bertini

end Q484.Curve


