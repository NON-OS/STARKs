"""Memory limits and setup errors of the verifier fuzz workers.

The same code runs on Linux and macOS. macOS refuses an RLIMIT_AS cap, so
there a worker runs without one and says so. A worker whose setup fails
reports the error on its first batch: a pool initializer that raises makes
multiprocessing start a new worker forever.
"""
import resource
import sys

INF = resource.RLIM_INFINITY
FAILED = None


def cap(soft):
    """Set the soft address space limit, never above the hard one. False
    where the system refuses the limit."""
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    if hard != INF and (soft == INF or soft > hard):
        soft = hard
    try:
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))
    except (ValueError, OSError):
        return False
    return True


def peak_mib():
    """Peak resident memory of this process. ru_maxrss counts KiB on
    Linux and bytes on macOS."""
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r >> (20 if sys.platform == "darwin" else 10)


def guarded(init):
    """init as a pool initializer that keeps its error instead of raising."""
    def go(*args):
        global FAILED
        try:
            init(*args)
        except BaseException as e:
            FAILED = repr(e)
    return go


def check():
    """Raise the setup error of this worker, if there was one."""
    if FAILED is not None:
        raise RuntimeError(f"worker setup failed: {FAILED}")
