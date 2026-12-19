import Q484.CrystalFull.JetSectionChord

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

theorem jetSection_cycle {G H k : Type*} [AddCommGroup G] [AddCommGroup H]
    [Field k] [DecidableEq k] (D : WeierstrassCurve k)
    (r : G →+ D.toAffine.Point) (N : ℕ) (hn : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 → ∃ P : G, r P = T)
    (q : G → H)
    (add : ∀ P Q, r P ≠ 0 → r Q ≠ 0 → r (P+Q) ≠ 0 →
      affineCoords D.toAffine (r P) false ≠ affineCoords D.toAffine (r Q) false →
      q (P+Q) = q P + q Q)
    (T : G) (ht : N • T = 0) (nt : r T ≠ 0) : N • q T = 0 := by
  have tors : N • r T = 0 := by rw [← map_nsmul,ht,map_zero]
  obtain ⟨U,hu,out⟩ := trace_slope_outside card _ tors nt hn
  obtain ⟨S,hs⟩ := lift U hu
  have avoid := trace_slope_orbit_outside tors out
  have eq (j : ℕ) : r (S+j • T) = U+j • r T := by rw [map_add,map_nsmul,hs]
  have e := trace_slope_telescope_nsmul q S T N (fun _ => 0) ht (by
    intro j _
    have ne := (avoid (j+1)).1
    have hnxt : r (S+(j+1) • T) ≠ 0 := by rw [eq]; exact ne
    rw [add_nsmul,one_nsmul,← add_assoc] at hnxt ⊢
    rw [sub_zero]
    apply add _ _ (by rw [eq]; exact (avoid j).1) nt hnxt
    rw [eq]
    exact (trace_slope_coordinate D.toAffine (r T) _ nt (avoid j).1
      (avoid j).2.1 (avoid j).2.2.1).symm)
  simpa using e

set_option maxHeartbeats 1500000 in
theorem jetSection_specialize {A F K : Type*} [CommRing A] [IsLocalRing A]
    [Field F] [Field K] [DecidableEq F] [DecidableEq K] [DecidableEq (ResidueField A)]
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι) (φ : A →+* K)
    [(W.map φ).IsElliptic] (D : WeierstrassCurve (ResidueField A))
    (r : (W.map ι).toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) (W.map ι) D r)
    (N : ℕ) (hn : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 → ∃ P, r P = T)
    (a b : A) (P : (W.map ι).toAffine.Point) (ht : N • P = 0) (nt : r P ≠ 0)
    (hx : ι a = affineCoords (W.map ι).toAffine P false)
    (hy : ι b = affineCoords (W.map ι).toAffine P true) :
    ∃ h : (W.map φ).toAffine.Nonsingular (φ a) (φ b),
      N • (Point.some (φ a) (φ b) h : (W.map φ).toAffine.Point) = 0 := by
  obtain ⟨q,coords,add⟩ := jetSection_transport W ι inj φ D r hr
  obtain ⟨h,he⟩ := coords P nt a b hx hy
  refine ⟨h,?_⟩
  rw [← he]
  exact jetSection_cycle D r N hn card lift q add P ht nt

end Q484.CrystalFull
