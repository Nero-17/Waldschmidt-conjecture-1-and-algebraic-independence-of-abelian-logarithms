import Q484.CrystalFull.TransportArrowComplete
import Q484.CrystalFull.TransportTorsorPrime31

namespace Q484.Crystal

theorem transportArrowPrime32 {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (A C : WeierstrassCurve.Affine ℤ_[p]) (f : ℤ_[p] →+* R)
    [(A.map f).IsElliptic] [(C.map f).IsElliptic]
    (hv : ¬ IsUnit (p : R)) (X : Matrix (Fin 2) (Fin 2) R) (n : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p : R)}) ^ (n + 1)))
    (sq : TransportArrowLevel p 1 (A.map f) (C.map f) (A.map f) (C.map f) X n Y) :
    let π := Ideal.Quotient.mk ((Ideal.span {(p : R)}) ^ (n + 1))
    (((torsorPrimeRelated31 C).map f).matrix hv).map π * X.map π =
      Y * (((torsorPrimeRelated31 A).map f).matrix hv).map π :=
  transport_arrow_level ((torsorPrimeRelated31 A).map f)
    ((torsorPrimeRelated31 C).map f) hv X n Y sq

#print axioms transportArrowPrime32
end Q484.Crystal
