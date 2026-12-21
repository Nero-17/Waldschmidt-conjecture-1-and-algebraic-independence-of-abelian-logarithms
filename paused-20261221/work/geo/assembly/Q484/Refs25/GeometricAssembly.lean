import Q484.Refs25.GeometricSources
import Q484.Refs25.TorsionClosed
import Q484.Refs25.TorsionConcrete

namespace Q484.Refs25

theorem GeometricSources.toSources (r : GeometricSources) : Sources :=
  r.assemble
    (fun K _ _ L _ _ _ => Q484.Local.fw_baseDim (K := K) (L := L))
    (fun K _ _ L _ _ _ => Q484.Local.fw_components (K := K) (L := L))

#print axioms GeometricSources.toSources
end Q484.Refs25
