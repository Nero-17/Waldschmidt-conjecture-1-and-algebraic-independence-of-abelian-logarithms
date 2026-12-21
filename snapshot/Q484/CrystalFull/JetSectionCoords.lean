import Q484.Crystal.TraceChangeResidue

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine

variable {R F k : Type*} [CommRing R] [Field F] [Field k]
    (i : R →+* F) (π : R →+* k) (E : WeierstrassCurve F) (D : WeierstrassCurve k)
    (r : E.toAffine.Point → D.toAffine.Point)

theorem jetSection_coords (hr : TracePointResidue i π E D r)
    (P : E.toAffine.Point) (hp : r P ≠ .zero) :
    ∃ a b : R, i a = affineCoords E.toAffine P false ∧ i b = affineCoords E.toAffine P true ∧
      π a = affineCoords D.toAffine (r P) false ∧ π b = affineCoords D.toAffine (r P) true := by
  cases P with
  | zero => exact (hp hr.origin).elim
  | some x y h =>
    have intg : ∃ a b : R, i a = x ∧ i b = y := by
      by_contra hn
      exact hp (hr.nonintegral x y h hn)
    obtain ⟨a,b,rfl,rfl⟩ := intg
    obtain ⟨hd,he⟩ := hr.integral a b h
    refine ⟨a,b,rfl,rfl,?_⟩
    rw [he]
    exact ⟨rfl,rfl⟩

variable [DecidableEq k] [DecidableEq F] [E.IsElliptic] [D.IsElliptic]

theorem jetSection_lifts (hr : TracePointResidue i π E D r) (N : ℕ)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 →
      ∃ P : E.toAffine.Point, N • P = 0 ∧ r P = T) :
    ∃ (s : D.toAffine.Point → E.toAffine.Point) (x y : D.toAffine.Point → R),
      ∀ T, N • T = 0 → T ≠ 0 →
        N • s T = 0 ∧ r (s T) = T ∧
        i (x T) = affineCoords E.toAffine (s T) false ∧
        i (y T) = affineCoords E.toAffine (s T) true ∧
        π (x T) = affineCoords D.toAffine T false ∧
        π (y T) = affineCoords D.toAffine T true := by
  classical
  have ex (T : D.toAffine.Point) : ∃ (P : E.toAffine.Point) (a b : R),
      N • T = 0 → T ≠ 0 → N • P = 0 ∧ r P = T ∧
      i a = affineCoords E.toAffine P false ∧ i b = affineCoords E.toAffine P true ∧
      π a = affineCoords D.toAffine T false ∧ π b = affineCoords D.toAffine T true := by
    by_cases ht : N • T = 0 ∧ T ≠ 0
    · obtain ⟨P,hP,he⟩ := lift T ht.1
      obtain ⟨a,b,ha,hb,hx,hy⟩ := jetSection_coords i π E D r hr P
        (fun h => ht.2 (he.symm.trans h))
      rw [he] at hx hy
      exact ⟨P,a,b,fun _ _ => ⟨hP,he,ha,hb,hx,hy⟩⟩
    exact ⟨0,0,0,fun h n => (ht ⟨h,n⟩).elim⟩
  choose s x y h using ex
  exact ⟨s,x,y,h⟩

theorem jetSection_match (hr : TracePointResidue i π E D r) (N : ℕ)
    (inj : ∀ P Q : E.toAffine.Point, N • P = 0 → N • Q = 0 → r P = r Q → P = Q)
    (T : D.toAffine.Point) (nt : T ≠ 0) (P : E.toAffine.Point)
    (hp : N • P = 0) (red : r P = T) (a b : R)
    (h : E.toAffine.Nonsingular (i a) (i b))
    (ht : N • (Point.some (i a) (i b) h : E.toAffine.Point) = 0)
    (hx : π a = affineCoords D.toAffine T false)
    (hy : π b = affineCoords D.toAffine T true) :
    i a = affineCoords E.toAffine P false ∧ i b = affineCoords E.toAffine P true := by
  obtain ⟨hd,he⟩ := hr.integral a b h
  have eq : (Point.some (i a) (i b) h : E.toAffine.Point) = P := by
    apply inj _ _ ht hp
    rw [he,red]
    cases T with
    | zero => exact (nt rfl).elim
    | some x y hxy =>
      rw [Point.some.injEq]
      exact ⟨hx,hy⟩
  rw [← eq]
  exact ⟨rfl,rfl⟩

end Q484.CrystalFull
