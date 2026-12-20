import Q484.CrystalFull.TransportCechSix

namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {R S : Type} [CommRing R] [CommRing S] (π : R →+* S)
  (A D : WeierstrassCurve R) [A.IsElliptic] [D.IsElliptic]
  (x : transportCechH1 D →ₗ[R] transportCechH1 A)

def cechLongLinear (M : Matrix (Fin 2) (Fin 2) S) : S × S →ₗ[S] S × S where
  toFun v := (v.1*M 0 0 + v.2*M 1 0, v.1*M 0 1 + v.2*M 1 1)
  map_add' v w := by ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' s v := by ext <;> simp [mul_add,mul_assoc]

def cechLiftReduce : transportCechH1 (D.map π) →ₗ[S] transportCechH1 (A.map π) :=
  (traceTransportBasis (A.map π)).equiv.toLinearMap.comp
    ((cechLongLinear ((cechLiftRows A D x).map π)).comp
      (traceTransportBasis (D.map π)).equiv.symm.toLinearMap)

theorem cechLiftReduce_rows :
    cechLiftRows (A.map π) (D.map π) (cechLiftReduce π A D x) =
      (cechLiftRows A D x).map π := by
  unfold cechLiftReduce
  generalize h : (cechLiftRows A D x).map π = M
  unfold cechLiftRows
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceTransportRowMatrix,cechLongLinear]

#print axioms cechLiftReduce_rows
end
end Q484.CrystalFull
