import Q484.HeightFull.LongManyReach
import Q484.HeightFull.VectorDiskMap
import Q484.HeightFull.VectorDiskCoordinateReverse
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
set_option maxHeartbeats 2500000

theorem vectorManyMap {V I : Type} [Finite V] [Finite I]
    (p : V → ℕ) [hp : ∀ v, Fact (p v).Prime]
    (K G : V → Type) [∀ v, NontriviallyNormedField (K v)] [∀ v, CharZero (K v)]
    [∀ v, IsUltrametricDist (K v)] [∀ v, CompleteSpace (K v)] [∀ v, AddCommGroup (G v)]
    [∀ v, NormedAlgebra ℚ_[p v] (K v)] [∀ v, FiniteDimensional ℚ_[p v] (K v)]
    (E : ∀ v, WeierstrassCurve (K v)) [∀ v, (E v).IsElliptic]
    (h1 : ∀ v, ‖(E v).a₁‖ ≤ 1) (h2 : ∀ v, ‖(E v).a₂‖ ≤ 1)
    (h3 : ∀ v, ‖(E v).a₃‖ ≤ 1) (h4 : ∀ v, ‖(E v).a₄‖ ≤ 1) (h6 : ∀ v, ‖(E v).a₆‖ ≤ 1)
    (π : ∀ v, G v →+ (E v).toAffine.Point) (b : ∀ v, G v → K v)
    (law : ∀ v a d, π v a ≠ 0 → π v d ≠ 0 → π v a + π v d ≠ 0 →
      b v (a+d) = b v a + b v d - (longAffineSlope (E v) (π v a) (π v d) + (E v).a₁/2))
    (axis : ∀ v a d, π v a = 0 ∨ π v d = 0 ∨ π v a + π v d = 0 → b v (a+d) = b v a + b v d)
    (P : ∀ v, I → G v) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ v, ∀ {L : Type} [NontriviallyNormedField L]
      [CharZero L] [IsUltrametricDist L] [CompleteSpace L] (g : K v →+* L), Isometry g → ∀ i,
      (jetPointMap (E v) g (π v (n • P v i)) = 0 ∧ ‖g (b v (n • P v i))‖ ≤ ((p v:ℝ)^6)⁻¹) ∨
      ∃ (x y : L) (h : ((E v).map g).toAffine.Nonsingular x y),
        jetPointMap (E v) g (π v (n • P v i)) = .some x y h ∧ (p v:ℝ)^20 ≤ ‖x‖ ∧
          ‖g (b v (n • P v i)) - y/x - ((E v).map g).a₁/2‖ ≤ ((p v:ℝ)^6)⁻¹ := by
  obtain ⟨W,T,hw,m,hm,good⟩ := longManyReach p K G E h1 h2 h3 h4 h6 π b law axis P
    (fun v => ((p v:ℝ)^10)⁻¹) (fun v => by
      have h : 0 < (p v:ℝ) := by exact_mod_cast (hp v).out.pos
      positivity)
  refine ⟨m,hm,?_⟩
  intro n hn v L _ _ _ _ g iso
  obtain ⟨u,hu⟩ := good n hn v
  apply vectorDiskMap (p v) (E v) g iso (fun i => π v (n • P v i)) (fun i => b v (n • P v i))
  intro i
  obtain ⟨proj,deep,small⟩ := hu i
  have hb := small.trans (min_le_right _ _)
  obtain ⟨hw',hf⟩ := hw v
  by_cases hz : (u i).val = 0
  · rw [hz,zetaZero (E v) (W v) (T v) hw' hf,add_zero] at hb
    rw [hz,longGroupPoint_zero] at proj
    exact .inl ⟨proj,hb⟩
  have he := (longPoint (p v) (E v) (W v) (T v) (h1 v) (h2 v) (h3 v) (h4 v) (h6 v)
    hw' hf _ (u i).property hz).1
  have eq := (WeierstrassCurve.Affine.equation_iff _ _).mpr he
  rw [longGroupPoint_some _ _ _ _ hz eq] at proj
  exact .inr ⟨_,_,_,proj,vectorDiskCoordinateReverse (p v) (E v) (W v) (T v)
    (h1 v) (h2 v) (h3 v) (h4 v) (h6 v) hw' hf _ hz (deep.trans (min_le_left _ _)) _ hb⟩
#print axioms vectorManyMap
end Q484.HeightDisk
