import Certificates.KernelPlain
import Certificates.KernelExamples
import Certificates.Examples
import Certificates.BestExamples
import Certificates.Paper
import Certificates.Run40
import Certificates.Run60

/-!
# Certificates for Ω_U2

The library `Certificates`, in the default build: Lean theorems `lo/2^r ≤ Ω_U2 ≤ hi/2^r` and
the fixed bits they give, checked by the kernel (`Certificates.KernelPlain`,
`Certificates.KernelExamples`) or by `native_decide` (`Certificates.Examples`,
`Certificates.BestExamples`), the bounds of the calls that `omega u2-run 40` and `omega u2-run 60`
print (`Certificates.Run40`, `Certificates.Run60`), the final interval of §6 of Calude &
Dinneen (2007) (in `Certificates.Examples`), and Table 2 and the partial sums of §6
(`Certificates.Paper`). The
modules import none of each other, so that Lake checks them in parallel. The slow kernel-checked
certificates in `Certificates/Deep/` are the library `ChaitinDeep`, outside the default build:
`lake build ChaitinDeep`.
-/
