import Lean
import Lean.Replay

/-! Kernel replay of safe project declarations against the external imports alone. -/
open Lean

def selected (m : Name) : Bool := (`Casimir).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Casimir}] {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut files := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if selected m then
      files := files + 1
      for i in data.imports do
        if !selected i.module && !base.any (fun j => j.module == i.module) then
          base := base.push {module := i.module}
      for info in data.constants do
        if info matches .axiomInfo _ then
          throw (IO.userError s!"unexpected axiom {info.name}")
        if !info.isUnsafe && !info.isPartial then
          decls := decls.insert info.name info
  let before ← importModules base {}
  if before.header.moduleNames.any selected then
    throw (IO.userError "the base contains project modules")
  let targets := #[`Casimir.Limit.film_amplitudes, `Casimir.Strict.log_gap,
    `Casimir.Spin.gibbs, `Casimir.Screen.rare_increment, `Casimir.Screen.rare_collar,
    `Casimir.Screen.screening_power, `Casimir.Clip.observation_cauchy, `Casimir.Secants.uniform_ratio, `Casimir.Midpoint.agreement_reweight, `Casimir.Midpoint.force_comparison, `Casimir.Midpoint.amplitude_ratio,
    `Casimir.CubicOrder.film_orders, `Casimir.Tetra.strict_fold, `Casimir.ExpGap.exp_gap,
    `Casimir.FoldCross.reflected_cov_of_involution, `Casimir.SoftCost.soft_cost,
    `Casimir.Packed.density, `Casimir.Slab.remove, `Casimir.Slab.strict_ratio,
    `Casimir.StrictFilm.limiting_ratio]
  for target in targets do
    unless decls.contains target do
      throw (IO.userError s!"missing target {target}")
  let after ← before.replay decls
  for (name,_) in decls do
    unless after.contains name do
      throw (IO.userError s!"missing declaration {name}")
  IO.println s!"Kernel replay passed for {files} modules and {decls.size} safe declarations."
  for target in targets do
    IO.println s!"Checked target {target}"
