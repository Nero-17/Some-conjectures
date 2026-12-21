import Q494.Defs

namespace Q494
open Filter UpperHalfPlane

theorem principal_upper (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (hg : g 1 0 = 0) :
    Tendsto (fun z : UpperHalfPlane => g • z) atImInfty atImInfty :=
  UpperHalfPlane.tendsto_smul_atImInfty hg

end Q494
