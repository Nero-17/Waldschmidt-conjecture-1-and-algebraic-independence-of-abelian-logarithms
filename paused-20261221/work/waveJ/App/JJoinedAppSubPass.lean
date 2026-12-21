import SubPassGreaterOne
import JActualAppIndex
import JU27Range
import Q484.Unnumbered.AppAComplexDistanceN6

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare Q484.U27Actual
open scoped Classical
local notation "J₉" => Fin 3 × Fin 3

theorem subPassDistance {κ : Type} [Fintype κ] {n m : ℕ}
    (e : Option κ ≃ J₉) (W : Submodule ℚ (J₉ → ℚ))
    (base : Module.Basis (Fin n) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) [T.FiniteIndex] (v : Module.Basis (Fin n) ℤ T)
    (x : J₉ → ℂ)
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ J₉)
      (complexSpace W : Set _) ≤ 1 / 2^m) :
    Metric.infDist (WithLp.toLp 2 (fun i => x (e i)) : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 (fun j i => (v j).val.val (e i))).range : Set _) ≤ 1 / 2^m := by
  let a : lattice W →+ (Option κ → ℤ) :=
    { toFun := fun y i => y.val (e i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply sublatticeEuclideanDistance T v a (fun i => x (e i)) m
  have hu := appAComplexDistanceN6 e W base x hd
  let P := (appAEuclideanMapN6 (fun j i => (base j).val (e i))).range
  obtain ⟨y,hy,he⟩ := P.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,P.zero_mem⟩ (WithLp.toLp 2 (fun i => x (e i)))
  have hyS : y ∈ Submodule.span ℂ (Set.range (fun u : lattice W =>
      (WithLp.toLp 2 (fun i => (a u i : ℂ)) : EuclideanSpace ℂ (Option κ)))) := by
    change y ∈ (appAEuclideanMapN6 (fun j i => (base j).val (e i))).range at hy
    rw [euclideanMapRange] at hy
    refine Submodule.span_mono ?_ hy
    rintro _ ⟨j,rfl⟩
    exact ⟨base j,rfl⟩
  exact (Metric.infDist_le_dist_of_mem hyS).trans (he.ge.trans hu)

set_option maxHeartbeats 900000 in
theorem actualSubPassMargin {κ : Type} [Fintype κ] [DecidableEq κ]
    {n N m B : ℕ} [NeZero N] (e : Option κ ≃ J₉) (he : e none = (0,0))
    (W : Submodule ℚ (J₉ → ℚ)) (base : Module.Basis (Fin (n+1)) ℤ (lattice W))
    (T : AddSubgroup (lattice W)) [T.FiniteIndex] (v : Module.Basis (Fin (n+1)) ℤ T)
    (hb : ∀ i j, ((v i).val.val j).natAbs ≤ B)
    (S : AddSubgroup (J₉ → ZMod N)) [Fintype S] (hm : S.index = m) (b : ℂ)
    (U : Matrix (Multiplicative (J₉ → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : J₉ => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (J₉ → ZMod N) ≃+ (J₉ → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hB : 0 < B)
    (large : (3 : ℝ)^9 < ((S.map g.toAddMonoidHom ⊔
      T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index : ℝ) / (B : ℝ)^(n+1))
    (z : ℤ) (hd : let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
      Metric.infDist (WithLp.toLp 2 (fun i : J₉ => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2) : EuclideanSpace ℂ J₉)
        (complexSpace W : Set _) ≤ 1 / 2^m) :
    Nonempty (SublatticeSideTest κ m z ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1)) := by
  let a : lattice W →ₗ[ℤ] (Option κ → ℤ) :=
    { toFun := fun y i => y.val (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := (reduceIntegral N).comp (lattice W).toAddSubgroup.subtype
  have hκ : Fintype.card (Option κ) = 9 := (Fintype.card_congr e).trans (by simp)
  have hpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have hbound : ∀ i j, |(a (v i).val j : ℝ)| ≤ (B : ℝ) := by
    intro i j
    change |((v i).val.val (e j) : ℝ)| ≤ _
    have hx := Int.ofNat_le.mpr (hb i (e j))
    rw [Int.natCast_natAbs] at hx
    exact_mod_cast hx
  have hi := (fullRankIndexBranches hκ base T v a (subBasisGreaterOne e W T v)
    f (S.map g.toAddMonoidHom) B hpos hbound large).1
  have hr : f.range = (lattice W).toAddSubgroup.map (reduceIntegral N) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  rw [hr] at hi
  have hp : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T.map f).index := by
    have hx := (lt_div_iff₀ (pow_pos hpos (n+1))).mp
      (lt_trans (by norm_num : (1:ℝ) < 3^9) large)
    rw [one_mul] at hx
    exact_mod_cast hx.le
  let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
  let point : J₉ → ℂ := fun i => (sepZ (2*Real.pi*Complex.I) z -
    (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) i.1 i.2
  have close := subPassDistance (n := n+1) (m := m) e W base T v point hd
  exact subPassGreaterOne (n := n) (N := N) (m := m) (B := B) e he W T v hb S hm b U hU g M hg hi hp z
    close

#print axioms actualSubPassMargin
end Q484.Tensor
