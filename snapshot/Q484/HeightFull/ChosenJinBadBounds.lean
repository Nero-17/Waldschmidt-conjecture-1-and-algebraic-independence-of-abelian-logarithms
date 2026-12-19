import Q484.JointCrystal.Entry75JinShiftedDeleted
import Q484.JointCrystal.Entry75JinPureCosts
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth NumberField
open scoped Classical
set_option maxHeartbeats 1800000
variable {K I S Term : Type} [NormedField K] [NumberField K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)
    (Q : I → Bs true)

theorem chosenJinBadAtoms (y : Multiplicative (Fin d → ZMod N)) (v : K → ℝ) (M : ℝ)
    (hm : ∀ i, v ((p:K)^3 * markedX (φs true (curveBoxMarkedPoint (labs true) Q i
      (y.toAdd (idx.symm .scalar)) (curveBoxPair idx (.inl i) y.toAdd)))) ≤ M)
    (hp : ∀ b j, v ((p:K)^3 * markedX (φs b (orbitPurePoint (labs b)
      (y.toAdd ∘ idx.symm) b j))) ≤ M) :
    ∀ w, v (entry75JinAtomicPure Ds Bs labs φs idx p Q y w) ≤ M := by
  rintro (i|j|j)
  · exact hm i
  · exact hp true j
  · exact hp false j

theorem chosenJinBadBounds (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → K)
    (words : S → (Fin d → ℕ) → Term → List (CurveBoxBlock I))
    (J r : ℕ) (hl : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (bad : FinitePlace K → Finset (Multiplicative (Fin d → ZMod N)))
    (bad' : InfinitePlace K → Finset (Multiplicative (Fin d → ZMod N)))
    (b : FinitePlace K → ℝ) (aa : InfinitePlace K → ℝ)
    (M H : FinitePlace K → ℝ) (hm : ∀ v, 1 ≤ M v) (hh : ∀ v, 0 ≤ H v)
    (hc : ∀ (v : FinitePlace K) u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, v (coeff u k t) ≤ H v)
    (hb : ∀ v, H v * M v ^ r ≤ (2:ℝ)^b v)
    (Mass Cap g : ℝ) (hmass : 1 ≤ Mass) (hcap : 0 ≤ Cap)
    (ht : ∀ (τ : K →ₐ[ℚ] ℂ) u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, ‖τ (coeff u k t)‖ ≤ Cap)
    (hcost : ∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) * (Cap * Mass^r) ≤ Real.exp g)
    (ha : ∀ v, Real.exp g ≤ (2:ℝ)^aa v) :
    let pure := entry75JinAtomicPure Ds Bs labs φs idx p Q
    (∀ (v : FinitePlace K) i, i ∉ bad v → ∀ w, v (pure i w) ≤ M v) →
    (∀ (v : InfinitePlace K) i, i ∉ bad' v → ∀ w, ‖v.embedding (pure i w)‖ ≤ Mass) →
    (∀ (v : FinitePlace K) i, i ∉ bad v → jinPureBounds support coeff words (pure i) J v ((2:ℝ)^b v) false) ∧
    (∀ (v : InfinitePlace K) i, i ∉ bad' v → jinPureBounds support coeff words (pure i) J
      (fun z => ‖v.embedding z‖) ((2:ℝ)^aa v) true) := by
  intro pure hf hi
  constructor
  · intro v i h
    refine ⟨r,M v,H v,hm v,hh v,hf v i h,?_⟩
    intro u k hk
    exact ⟨fun t ht' => ⟨hc v u k hk t ht',hl u k hk t ht'⟩,by simpa using hb v⟩
  · intro v i h
    refine ⟨r,Mass,Cap,hmass,hcap,hi v i h,?_⟩
    intro u k hk
    let τ : K →ₐ[ℚ] ℂ := { v.embedding with commutes' := by intro x; simp }
    exact ⟨fun t ht' => ⟨ht τ u k hk t ht',hl u k hk t ht'⟩,
      by simpa using (hcost u k hk).trans (ha v)⟩
#print axioms chosenJinBadAtoms
#print axioms chosenJinBadBounds
end Q484.HeightGrid
