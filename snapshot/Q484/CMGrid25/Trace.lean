import Q484.Criterion.TraceData

namespace Q484.Signed
open Q484.Criterion Q484.Spectral NumberField

/-- At a vanishing specialization the finite trace certificate is equivalent
to exclusion of simultaneous approximants on the specified sample set. -/
theorem trace_iff_grid_exclusion {E I K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]
    {fp : K} (hfp : fp = 0) (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (d f : I → ℂ) (Z : I → E) (a : I) (radius : ℝ) :
    Nonempty (TraceData fp W Φ d f Z a radius) ↔
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
        (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
          ‖transformedSample d f Z a i - z‖ ≤ radius) → False) := by
  constructor
  · rintro ⟨T⟩
    exact T.exclude hfp
  intro exclude
  refine ⟨{
    F := ℚ
    J := Unit
    A := Unit
    Y := fun _ => 1
    rounded := fun _ => 1
    X := fun _ => 0
    j := ()
    hj := rfl
    q := 8
    hq := by decide
    R := fun _ => (algebraMap (RingOfIntegers ℚ) ℚ).range
    frac := ?_
    congruent := ?_
    err := by simp
    s := {()}
    cost := fun _ => 0
    u := fun _ => 1
    len := fun _ => 3
    C := 0
    H := 0
    γ := 1
    ε := 0
    scale := 1
    data := 0
    ideal := 2
    δ := 0
    hstep := by intros; norm_num
    hu := by simp
    hlen := by norm_num
    hγ := by norm_num
    hdim := by norm_num
    hgap := by norm_num
    hideal := by norm_num
    hslack := by norm_num
    t := 4
    z := 8
    B₁ := 0
    B₂ := 0
    overhead := 0
    r := 0
    tol := 0
    m := 1
    Dhalf := 8
    ht := by norm_num
    hr := by norm_num
    he := le_rfl
    hm := by norm_num
    hD := by norm_num
    hq' := by norm_num
    interp := ?_
    atg := by intro _; norm_num
    size := by norm_num
    small := by norm_num
    budget := by norm_num
  }⟩
  · intro M hm r hr
    obtain ⟨y, rfl⟩ := hr
    haveI : M.IsMaximal := hm
    exact ⟨1, (show M.IsPrime from inferInstance).one_notMem, y, by simp⟩
  · intro _ M _
    exact ⟨0, (algebraMap (RingOfIntegers ℚ) ℚ).range.zero_mem, by simp⟩
  · intro h y hw hk hc
    exact (exclude h fun i => ⟨y i, ⟨hw i, hk i⟩, hc i⟩).elim

end Q484.Signed
