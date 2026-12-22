module index where

-- continuation monad
import Inception.Cont.Base
import Inception.Cont.Repr

-- lambda calculus
import Inception.Lam.Syntax
import Inception.Lam.CBV
import Inception.Lam.CK
import Inception.Lam.CEK

-- lambda calculus with pattern matching
import Inception.LamPm.Syntax
import Inception.LamPm.CBV
import Inception.LamPm.CK
import Inception.LamPm.CEK

-- parameter theories
import Inception.Param.Theory
import Inception.Param
import Inception.Param.Sem
import Inception.Param.Map
import Inception.Param.Examples

-- system L
import Inception.SystemL.Syntax
import Inception.SystemL.Equations
import Inception.SystemL.CBV
import Inception.SystemL.SN
import Inception.SystemL.Examples

-- substitution calculus
import Inception.Sub.Syntax
import Inception.Sub.Machine
import Inception.Sub.Semantics
import Inception.Sub.Examples

-- inception calculus
import Inception.Inc.Syntax
import Inception.Inc.CPS

-- inception calculus with values
import Inception.IncV.Syntax
import Inception.IncV.Machine

-- inception calculus with values and sums
import Inception.IncSum.Syntax
import Inception.IncSum.Machine
import Inception.IncSum.Semantics
import Inception.IncSum.Simulation
import Inception.IncSum.Examples
import Inception.IncSum.Equations

-- lambda-lambda-bar calculus
import Inception.LamLamBar.Syntax
import Inception.LamLamBar.Equations
import Inception.LamLamBar.CPS

-- translations
-- Translation.Src.Tgt goes Src to Tgt
import Inception.Translation.Sub.SystemL
import Inception.Translation.Inc.SystemL
import Inception.Translation.Sub.LamLamBar
import Inception.Translation.Inc.LamLamBar
import Inception.Translation.LamLamBar.SystemL
import Inception.Translation.Sub.Triangle
import Inception.Translation.Inc.Triangle
import Inception.Translation.IncSum.LamLamBar
import Inception.Translation.IncSum.SystemL
import Inception.Translation.IncSum.Triangle

-- bisimulations
-- Bisim.Src.Tgt relates Src's machine to Tgt's
import Inception.Bisim.Sub.SystemL
import Inception.Bisim.Sub.Triangle
import Inception.Bisim.IncSum.SystemL
import Inception.Bisim.IncSum.Triangle

-- all modules
import Inception.Everything
