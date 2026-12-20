import Q484.HeightFull.LongDiskReach
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries
set_option maxHeartbeats 2500000

theorem longManyReach {V I : Type} [Finite V] [Finite I]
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
    (P : ∀ v, I → G v) (R : V → ℝ) (hr : ∀ v, 0 < R v) :
    ∃ W T : ∀ v, PowerSeries (K v),
    (∀ v, LongWEquation (E v) (W v) ∧
      derivative (X*T v) = PowerSeries.subst (X*T v) (longField (E v) (W v))) ∧
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ v, ∃ u : I → parameterDisk (p v) (K v), ∀ i,
      π v (n • P v i) = longGroupPoint (E v) (W v) (T v) (u i).val ∧
      ‖(u i).val‖ ≤ min (R v) ((p v:ℝ)^6)⁻¹ ∧
      ‖b v (n • P v i) + longL (E v) (W v) (T v) (u i).val‖ ≤ min (R v) ((p v:ℝ)^6)⁻¹ := by
  choose W T hw ht H e he m hm good using fun v =>
    longDiskReach (p v) (E v) (h1 v) (h2 v) (h3 v) (h4 v) (h6 v)
      (π v) (b v) (law v) (axis v) (P v) (R v) (hr v)
  classical
  letI := Fintype.ofFinite V
  refine ⟨W,T,fun v => ⟨hw v,ht v⟩,∏ v, m v,Finset.prod_pos (fun v _ => hm v),?_⟩
  intro n hn v
  obtain ⟨u,hu⟩ := good v n (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) hn)
  exact ⟨u,fun i => ⟨(hu i).1.trans (he v _),(hu i).2⟩⟩

#print axioms longManyReach
end Q484.HeightDisk
