import Q484.CrystalFull.JetTorsionSlope
import Q484.CrystalFull.JetTorsionValue

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
    [Field F] [CharZero F] [Field K] [CharZero K]
    [DecidableEq (ResidueField A)]

omit [DecidableEq (ResidueField A)] in
theorem jetSection_ne {L : Type*} [Field L] (f : A →+* L) {x y : A}
    (h : residue A x ≠ residue A y) : f x ≠ f y := by
  have hu : IsUnit (x-y) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_sub]; exact sub_ne_zero.mpr h)
  simpa only [map_sub,sub_ne_zero] using (hu.map f).ne_zero

omit [DecidableEq (ResidueField A)] in
theorem jetSection_slope (φ : A →+* F) (E : WeierstrassCurve.Affine F)
    (x y u v : A) (a b c : F) (sep : residue A x ≠ residue A u)
    (rep : TraceSlopeRep E (φ x) (φ y) (φ u) (φ v)
      (a-E.a₁/2) (b-E.a₁/2) (c-E.a₁/2)) :
    c-E.a₁/2 = (a-E.a₁/2)+(b-E.a₁/2)-(φ y-φ v)/(φ x-φ u) := by
  have hu : IsUnit (x-u) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_sub]; exact sub_ne_zero.mpr sep)
  have hx := (hu.map φ).ne_zero
  rw [map_sub,sub_ne_zero] at hx
  exact trace_slope_zeta_pair E _ _ _ _ _ _ _ hx rep

set_option maxHeartbeats 2400000 in
theorem jetSection_value
    (W : WeierstrassCurve.Affine (ResidueField A)) [W.IsElliptic]
    (N : ℕ) (hn : 0 < N) (unit : IsUnit (N : A))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → A)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue A (x P) = affineCoords W P false)
    (ι : A →+* F) (inj : Function.Injective ι) (φ : A →+* K)
    (E : WeierstrassCurve.Affine F) (V : WeierstrassCurve.Affine K)
    (b : W.Point → F) (B : W.Point → K)
    (src : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      residue A (x P) ≠ residue A (x Q) →
      TraceSlopeRep E (ι (x P)) (ι (y P)) (ι (x Q)) (ι (y Q))
        (b P-E.a₁/2) (b Q-E.a₁/2) (b (P+Q)-E.a₁/2))
    (dst : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      residue A (x P) ≠ residue A (x Q) →
      TraceSlopeRep V (φ (x P)) (φ (y P)) (φ (x Q)) (φ (y Q))
        (B P-V.a₁/2) (B Q-V.a₁/2) (B (P+Q)-V.a₁/2)) :
    ∃ d : W.Point → A, ∀ T, N • T = 0 → T ≠ 0 →
      ι (d T) = b T-E.a₁/2 ∧ φ (d T) = B T-V.a₁/2 := by
  classical
  have lift (T : W.Point) : ∃ a : A, N • T = 0 → T ≠ 0 → ι a = b T-E.a₁/2 := by
    by_cases h : N • T = 0 ∧ T ≠ 0
    · obtain ⟨a,ha⟩ := trace_slope_section ι W N hn unit card x y
        (fun P => b P-E.a₁/2) red (fun P Q hp hq np nq sep =>
          jetSection_slope ι E _ _ _ _ _ _ _ sep (src P Q hp hq np nq sep)) T h.1 h.2
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨0,fun ht nt => (h ⟨ht,nt⟩).elim⟩
  choose d hd using lift
  refine ⟨d, fun T ht nt => ⟨hd T ht nt, ?_⟩⟩
  obtain ⟨S,hs,out⟩ := trace_slope_outside card T ht nt hn
  have tors (j : ℕ) : N • (S+j • T) = 0 := by
    rw [nsmul_add,← mul_nsmul,Nat.mul_comm j N,mul_nsmul,ht,hs,nsmul_zero,add_zero]
  have avoid := trace_slope_orbit_outside ht out
  have sep (j : ℕ) : residue A (x (S+j • T)) ≠ residue A (x T) := by
    obtain ⟨ne,hp,hm,_⟩ := avoid j
    rw [red _ (tors j) ne,red _ ht nt]
    exact (trace_slope_coordinate W T _ nt ne hp hm).symm
  apply jetTorsionValue φ N hn S T ht x (fun U => 2*y U) d (fun U => B U-V.a₁/2)
    (fun j _ => jetSection_ne φ (sep j))
  · intro j _
    dsimp only
    have h := jetSection_slope ι E _ _ _ _ _ _ _ (sep j)
      (src _ _ (tors j) ht (avoid j).1 nt (sep j))
    have hnxt : ι (d (S+j • T+T)) = b (S+j • T+T)-E.a₁/2 := by
      simpa only [add_nsmul,one_nsmul,← add_assoc] using hd _ (tors (j+1)) (avoid (j+1)).1
    apply inj
    simp only [map_mul,map_sub,map_add,map_ofNat,hd _ (tors j) (avoid j).1,hd _ ht nt,hnxt,h]
    field_simp [sub_ne_zero.mpr (jetSection_ne ι (sep j))]
    <;> ring
  · intro j _
    dsimp only
    have h := jetSection_slope φ V _ _ _ _ _ _ _ (sep j)
      (dst _ _ (tors j) ht (avoid j).1 nt (sep j))
    rw [h,map_mul,map_mul,map_ofNat,← mul_sub]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0)]

end Q484.CrystalFull
