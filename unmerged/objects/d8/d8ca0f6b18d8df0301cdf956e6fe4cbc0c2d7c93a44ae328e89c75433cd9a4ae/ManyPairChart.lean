import Q484.JointCrystal.ManyNodeDecode
import Q484.FourierCut.ChartKeepScale

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Scales Q484.FourierCut
open WeierstrassCurve.Affine Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (h : Fin d ≃ Letter ι)
    (N : ℕ) [NeZero N]

def manyPairColumn (b : Option ι × Fin 2) (y : Fin d → ZMod N) : Fin 2 → ZMod N :=
  fun a => y (h.symm (b.1,a,b.2))

def manyPairChartSet : Finset (Fin d → ZMod N) :=
  univ.biUnion fun b => univ.filter fun y => manyPairColumn h N b y = 0

theorem manyPairZeroBound (b : Option ι × Fin 2) :
    (univ.filter (fun y => manyPairColumn h N b y = 0)).card * N^2 ≤
      Nat.card (Fin d → ZMod N) := by
  let shift (v : Fin 2 → ZMod N) (i : Fin d) := v (h i).2.1
  let f := fun y => if manyPairColumn h N b y = 0 then (1:ℕ) else 0
  have add (y : Fin d → ZMod N) (v : Fin 2 → ZMod N) :
      manyPairColumn h N b (y + shift v) = manyPairColumn h N b y + v := by
    funext a
    simp [manyPairColumn,shift]
  have point (y : Fin d → ZMod N) : (∑ v : Fin 2 → ZMod N, f (y + shift v)) ≤ 1 := by
    simp only [f,add]
    refine (Equiv.sum_comp (Equiv.addLeft (manyPairColumn h N b y))
      (fun v => if v = 0 then (1:ℕ) else 0)).le.trans ?_
    simp
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_comm] at total
  have hx (v : Fin 2 → ZMod N) :
      (∑ x, f (x + shift v)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (shift v)) f
  simp only [hx,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,ZMod.card,Fintype.card_fin,mul_one] at total
  rw [card_filter,Nat.card_eq_fintype_card,mul_comm]
  simpa only [Fintype.card_fun,ZMod.card,Fintype.card_fin] using total

theorem manyPairChartBound :
    (manyPairChartSet h N).card * N^2 ≤
      Fintype.card (Option ι × Fin 2) * Nat.card (Fin d → ZMod N) := by
  unfold manyPairChartSet
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s:=univ) (fun b _ => manyPairZeroBound h N b))

theorem manyPairChartKeep {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (M : IntermediateField K Ω) [DecidableEq M] (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val) :
    ∀ y ∉ manyPairChartSet h N, ∀ i j, (P y i j).val ≠ 0 := by
  intro y hy i j hz
  have he : manyNodeDecode betti N (y ∘ h.symm) i j = 0 := by
    apply Subtype.ext
    rw [← hp,hz,map_zero]
    rfl
  let e := (betti i).basis N (NeZero.ne N)
  change e.symm (y (h.symm (i,0,j)), y (h.symm (i,1,j))) = 0 at he
  have pair := congrArg e he
  rw [AddEquiv.apply_symm_apply,map_zero] at pair
  apply hy
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  funext a
  fin_cases a
  · exact congrArg Prod.fst pair
  · exact congrArg Prod.snd pair

theorem manyPairChart {m D : ℕ → ℕ} (paper : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ [NeZero (m i ^ k)],
      (manyPairChartSet h (m i^k)).card * ⌊smoothR (m i)⌋₊^40 ≤ Fintype.card (Fin d → ZMod (m i^k)) := by
  filter_upwards [chart_keep_scale paper hk (Fintype.card (Option ι × Fin 2))] with i size
  intro hn
  exact size _ (manyPairChartBound h _)

#print axioms manyPairChartKeep
#print axioms manyPairChart
end
end Q484.JointCrystal

