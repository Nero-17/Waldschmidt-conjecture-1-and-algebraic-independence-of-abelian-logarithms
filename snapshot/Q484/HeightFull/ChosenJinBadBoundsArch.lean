import Q484.HeightFull.ChosenJinBadBounds
import Q484.HeightFull.ChosenJinBadArchRows
namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth NumberField
open scoped Classical
set_option maxHeartbeats 1800000
variable {K I : Type} [NormedField K] [NumberField K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)
    (Q : I → Bs true)

theorem chosenJinBadBoundsArch (v : InfinitePlace K) (C : ℝ)
    (y : Multiplicative (Fin d → ZMod N))
    (hy : y.toAdd ∉ chosenJinBadArch idx (labs false) (labs true)
      (fun a => markedX (φs false a)) (fun a => markedX (φs true a)) v C Q) :
    ∀ w, ‖v.embedding (entry75JinAtomicPure Ds Bs labs φs idx p Q y w)‖ ≤
      (p:ℝ)^3 * (C*N^2) := by
  obtain ⟨hm,ht,hf⟩ := chosenJinBadArchGood idx (labs false) (labs true)
    (fun a => markedX (φs false a)) (fun a => markedX (φs true a)) v C Q y.toAdd hy
  have mul (a : K) (ha : ‖v.embedding a‖ ≤ C*N^2) :
      ‖v.embedding ((p:K)^3 * a)‖ ≤ (p:ℝ)^3 * (C*N^2) := by
    rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  apply chosenJinBadAtoms Ds Bs labs φs idx p Q y (fun a => ‖v.embedding a‖)
  · exact fun i => mul _ (hm i).2
  · rintro (_|_) j
    · exact mul _ (hf j).2
    · exact mul _ (ht j).2
#print axioms chosenJinBadBoundsArch
end Q484.HeightGrid
